import Characters
noncomputable section
namespace Two
open Finset F16
variable {p d k : ℕ} [Fact p.Prime]

structure Mat (p k : ℕ) where
  a : Fin k → ZMod p
  b : Fin k → ZMod p

def Mat.rank (M : Mat p k) := ∀ s t : ZMod p,
  (∀ i, M.a i * s + M.b i * t = 0) → s = 0 ∧ t = 0
def Mat.nz (M : Mat p k) := ∀ i, M.a i ≠ 0 ∨ M.b i ≠ 0

abbrev U (p d : ℕ) := V p d × V p d
def row (M : Mat p k) (u : U p d) (i : Fin k) : V p d := M.a i • u.1 + M.b i • u.2
def res (M : Mat p k) (x : Fin k → V p d) : U p d :=
  (∑ i, M.a i • x i, ∑ i, M.b i • x i)
abbrev Sol (M : Mat p k) (d : ℕ) := {x : Fin k → V p d // res M x = 0}
def enum (M : Mat p k) (d : ℕ) (x : Sol M d) : Fin k → V p d := x.val
instance sol_ne (M : Mat p k) (d : ℕ) : Nonempty (Sol M d) :=
  ⟨⟨0,by simp [res]⟩⟩

lemma row_zero (M : Mat p k) (hr : M.rank) (u : U p d) : row M u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have e (j : Fin d) := hr (u.1 j) (u.2 j) (fun i => congrFun (congrFun h i) j)
    exact Prod.ext (funext fun j => (e j).1) (funext fun j => (e j).2)
  rintro rfl
  ext; simp [row]

lemma ch_scale (a : ZMod p) (x y : V p d) : ch (a • x) y = ch x (a • y) := by
  simp [ch,mul_assoc,mul_left_comm]

lemma ch_total (x : Fin k → V p d) (u : V p d) :
    ∏ i, ch u (x i) = ch u (∑ i, x i) := by
  suffices ∀ s : Finset (Fin k), ∏ i ∈ s, ch u (x i) = ch u (∑ i ∈ s, x i) from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [ch_swap u 0]
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha,ih,ch_swap u (_+_),ch_add]
    rw [ch_swap (x a) u,ch_swap (∑ i ∈ s, x i) u]

lemma row_char (M : Mat p k) (u : U p d) (x : Fin k → V p d) :
    ∏ i, ch (row M u i) (x i) = ch u.1 (res M x).1 * ch u.2 (res M x).2 := by
  simp only [row,ch_add,ch_scale,prod_mul_distrib,ch_total,res]

lemma delta (M : Mat p k) (x : Fin k → V p d) :
    ∑ u : U p d, ∏ i, ch (row M u i) (x i) =
    if res M x = 0 then (Fintype.card (V p d):ℂ)^2 else 0 := by
  simp_rw [row_char]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,← sum_mul,ch_swap _ (res M x).1,ch_swap _ (res M x).2,ch_sum]
  simp only [Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  split_ifs <;> simp_all [sq]

lemma orth_sum (a b : Fin k → V p d) :
    ∑ x : Fin k → V p d, (∏ i, ch (a i) (x i)) * ∏ i, ch (-(b i)) (x i) =
    if a = b then (Fintype.card (V p d):ℂ)^k else 0 := by
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => V p d) (fun i y => ch (a i) y * ch (-(b i)) y)]
  simp_rw [ch_pair]
  split_ifs with h
  · simp [h]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

lemma count_core (M : Mat p k) (a : Fin k → V p d) :
    (Fintype.card (V p d):ℂ)^2 * (∑ x : Sol M d, ∏ i, ch (a i) (x.val i)) =
    (Fintype.card (V p d):ℂ)^k * ∑ u : U p d, if a = row M u then (1:ℂ) else 0 := by
  let f := fun x : Fin k → V p d => ∏ i, ch (a i) (x i)
  have hs : ∑ x : Sol M d, f x.val = ∑ x, if res M x = 0 then f x else 0 := by
    rw [← sum_filter,← sum_subtype_eq_sum_filter]
    simp
  change _ * (∑ x : Sol M d, f x.val) = _
  rw [hs,mul_sum]
  calc
    _ = ∑ x, f x * ∑ u : U p d, ∏ i, ch (-(row M u i)) (x i) := by
      apply sum_congr rfl
      intro x _
      have e (u : U p d) (i : Fin k) : -(row M u i) = row M (-u) i := by simp [row,add_comm]
      simp_rw [e]
      have hn : (∑ u : U p d, ∏ i, ch (row M (-u) i) (x i)) = ∑ u : U p d, ∏ i, ch (row M u i) (x i) :=
        Equiv.sum_comp (Equiv.neg (U p d)) (fun u => ∏ i, ch (row M u i) (x i))
      rw [hn,delta]
      split <;> ring
    _ = _ := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      rw [show (∑ x, f x * ∏ i, ch (-(row M u i)) (x i)) = _ from orth_sum a (row M u)]
      split <;> ring
end Two
