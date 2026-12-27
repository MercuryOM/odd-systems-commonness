import Boundary
noncomputable section
namespace F16
open Finset
open scoped ComplexConjugate
variable {H X : Type} [Fintype H] [Fintype X]

lemma flip_factor {p q : ℕ} (hne : p ≠ q) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^p * (conj z)^q = -1 := by
  have aux {a b : ℕ} (hab : b < a) :
      ∃ z : ℂ, ‖z‖ = 1 ∧ z^a * (conj z)^b = -1 := by
    let z := (-1:ℂ)^(((a-b:ℕ):ℂ)⁻¹)
    have hn : a-b ≠ 0 := by omega
    have he : z^(a-b) = -1 := Complex.cpow_nat_inv_pow _ hn
    have hz : ‖z‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg _) zero_le_one hn).mp
      rw [← norm_pow,he]
      simp
    refine ⟨z,hz,?_⟩
    calc
      _ = z^(a-b+b) * (conj z)^b := by rw [Nat.sub_add_cancel hab.le]
      _ = -1 := by rw [pow_add,he,mul_assoc,← mul_pow,Complex.mul_conj',hz]; simp
  rcases lt_or_gt_of_ne hne with h|h
  · obtain ⟨z,hz,he⟩ := aux h
    exact ⟨conj z,by simpa,by rw [starRingEnd_self_apply,mul_comm]; exact he⟩
  exact aux h

lemma flip_term (B : Table H) (h : ¬ B.Paired) :
    ∃ u : H → ℂ, (∀ a, ‖u a‖ = 1) ∧ term B u = -1 := by
  classical
  unfold Table.Paired at h
  push Not at h
  obtain ⟨a,ha⟩ := h
  obtain ⟨z,hz,he⟩ := flip_factor ha
  refine ⟨fun b => if b = a then z else 1,fun b => ?_,?_⟩
  · dsimp only; split <;> simp [hz]
  unfold term
  rw [prod_eq_single a]
  · simpa using he
  · intro b _ hb; simp [hb]
  · simp

lemma term_prod (B : Table H) (u : X → H → ℂ) :
    term B (fun a => ∏ x, u x a) = ∏ x, term B (u x) := by
  unfold term
  simp only [map_prod,← prod_pow,← prod_mul_distrib]
  rw [prod_comm]

theorem phase_negative [Nonempty X] (T : X → Table H) (h : ∀ i, ¬ (T i).Paired)
    (w : X → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ z : H → ℂ, (∀ a, ‖z a‖ = 1) ∧ ∑ x, w x * (term (T x) z).re < 0 := by
  classical
  choose u hu flip using fun i => flip_term (T i) (h i)
  let v := fun i (b : Bool) (a : H) => if b then u i a else (1:ℂ)
  let z := fun (b : X → Bool) (a : H) => ∏ i, v i (b i) a
  have unit (b : X → Bool) (a : H) : ‖z b a‖ = 1 := by
    unfold z
    rw [norm_prod]
    apply prod_eq_one
    intro i _
    unfold v
    split <;> simp [hu]
  have kill (x : X) : (∑ b : X → Bool, term (T x) (z b)) = 0 := by
    have hh (b : X → Bool) : term (T x) (z b) = ∏ i, term (T x) (v i (b i)) :=
      term_prod _ (fun i => v i (b i))
    simp_rw [hh]
    rw [← Fintype.prod_sum (fun i b => term (T x) (v i b))]
    apply prod_eq_zero (mem_univ x)
    rw [Fintype.sum_bool]
    have hv : v x true = u x := rfl
    rw [hv,flip]
    simp [v,term]
  let F := fun b => ∑ x, w x * (term (T x) (z b)).re
  have zero : ∑ b, F b = 0 := by
    unfold F
    rw [sum_comm]
    apply sum_eq_zero
    intro x _
    rw [← mul_sum,← Complex.re_sum,kill]
    simp
  by_contra! hn
  have nn (b : X → Bool) : 0 ≤ F b := hn _ (unit b)
  have pos : 0 < F (fun _ => false) := by
    apply sum_pos
    · intro x _
      simpa [z,v,term] using hw x
    exact univ_nonempty
  exact (pos.trans_le (single_le_sum (fun b _ => nn b) (mem_univ _))).ne zero.symm
end F16
