import MatrixBase
noncomputable section
namespace Two
open Finset F16
variable {p d k : ℕ} [Fact p.Prime] {F : Type} [Fintype F]

lemma card_eq (M : Mat p k) (hr : M.rank) (d : ℕ) :
    (Fintype.card (V p d):ℂ)^2 * Fintype.card (Sol M d) = (Fintype.card (V p d):ℂ)^k := by
  have h := count_core M (0 : Fin k → V p d)
  have eq (u : U p d) : (0 : Fin k → V p d) = row M u ↔ u = 0 :=
    eq_comm.trans (row_zero M hr u)
  simpa only [Pi.zero_apply,ch_zero,prod_const_one,sum_const,card_univ,nsmul_eq_mul,
    eq,sum_ite_eq',mem_univ,ite_true,mul_one] using h

lemma average_char (M : Mat p k) (hr : M.rank) (a : Fin k → V p d) :
    (∑ x : Sol M d, ∏ i, ch (a i) (x.val i)) / (Fintype.card (Sol M d):ℂ) =
    ∑ u : U p d, if a = row M u then (1:ℂ) else 0 := by
  rw [div_eq_iff (by exact_mod_cast Fintype.card_ne_zero)]
  apply mul_left_cancel₀ (show (Fintype.card (V p d):ℂ)^2 ≠ 0 from
    pow_ne_zero 2 (by exact_mod_cast Fintype.card_ne_zero))
  rw [count_core,← card_eq M hr]
  ring

def extend (e : Option F → V p d) (w : Option F → ℂ) (y : V p d) :=
  ∑ a, if e a = y then w a else 0

omit [Fact p.Prime] in
lemma extend_eq (e : Option F → V p d) (he : Function.Injective e) (w : Option F → ℂ)
    (a : Option F) : extend e w (e a) = w a := by
  unfold extend
  rw [sum_eq_single a]
  · simp
  · intro b _ hb
    exact ite_eq_right (fun h => hb (he h))
  simp

omit [Fact p.Prime] in
lemma extend_out (e : Option F → V p d) (w : Option F → ℂ) (y : V p d)
    (h : ∀ a, e a ≠ y) : extend e w y = 0 := by simp [extend,h]

theorem contraction_rows (M : Mat p k) (hr : M.rank) (e : Option F → V p d) (w : Option F → ℂ) :
    contraction (enum M d) (fun a => ch (e a)) w =
      ∑ u : U p d, ∏ i, extend e w (row M u i) := by
  have he (t : Fin k → Option F) :
      kernel (enum M d) (fun a => ch (e a)) t = ∑ u : U p d, if (e ∘ t) = row M u then (1:ℂ) else 0 :=
    average_char M hr (e ∘ t)
  unfold contraction
  simp_rw [he,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u _
  unfold extend
  rw [Fintype.prod_sum (κ := fun _ : Fin k => Option F)
    (fun i a => if e a = row M u i then w a else 0)]
  apply sum_congr rfl
  intro t _
  split_ifs with h
  · rw [one_mul]
    exact prod_congr rfl (fun i _ => (ite_eq_left (show e (t i) = row M u i from congrFun h i)).symm)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [zero_mul]
  exact (prod_eq_zero (mem_univ i) (ite_eq_right hi)).symm

def NoSingle (M : Mat p k) := ∀ (i : Fin k) (s t : ZMod p),
  (∀ j, j ≠ i → M.a j * s + M.b j * t = 0) → s = 0 ∧ t = 0

lemma marginal_char (M : Mat p k) (hr : M.rank) (hs : NoSingle M) (i : Fin k)
    (z : V p d) (hz : z ≠ 0) : ∑ x : Sol M d, ch z (x.val i) = 0 := by
  let a : Fin k → V p d := fun j => if j = i then z else 0
  have miss (u : U p d) : a ≠ row M u := by
    intro h
    have e (l : Fin d) := hs i (u.1 l) (u.2 l) (fun j hj => by
      change row M u j l = 0
      rw [← h]
      simp [a,hj])
    have eq : u = 0 := Prod.ext (funext fun l => (e l).1) (funext fun l => (e l).2)
    rw [(row_zero M hr u).mpr eq] at h
    exact hz (by simpa [a] using congrFun h i)
  have h := average_char M hr a
  have aux (x : Sol M d) : (∏ j, ch (a j) (x.val j)) = ch z (x.val i) := by
    rw [prod_eq_single i]
    · simp [a]
    · intro j _ hj; simp [a,hj]
    simp
  simp only [aux,ite_eq_right (miss _),sum_const_zero] at h
  exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast Fintype.card_ne_zero)

lemma uniform (M : Mat p k) (hr : M.rank) (hs : NoSingle M) (d : ℕ) :
    UniformCols (enum M d) := by
  intro i g
  apply Complex.ofReal_injective
  unfold avg
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_natCast]
  have eq : ∑ x : Sol M d, (g (enum M d x i) : ℂ) =
      fourier g 0 * (Fintype.card (Sol M d) : ℂ) := by
    simp_rw [inversion g]
    rw [sum_comm,sum_eq_single 0]
    · simp [mul_comm]
    · intro z _ hz
      rw [← mul_sum]
      change fourier g z * (∑ x : Sol M d, ch z (x.val i)) = 0
      rw [marginal_char M hr hs i z hz,mul_zero]
    simp
  rw [eq,mul_div_cancel_right₀ _ (by exact_mod_cast Fintype.card_ne_zero)]
  simp [fourier]
end Two
