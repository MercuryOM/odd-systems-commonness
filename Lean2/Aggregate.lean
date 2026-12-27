import Bound
noncomputable section
namespace F16
open Finset
variable {S I J H X : Type*} [Fintype S] [Fintype I] [Fintype J] [Fintype H] [Fintype X]

def gap (k : ℕ) (r : I → ℕ) (b : J → ℕ) (m : ℝ) (T : I → ℝ) (U : J → ℝ) :=
  (E m k - 1) + (∑ j, E m (b j) * U j) + ∑ i, D m (r i) * T i

theorem aggregate (k : ℕ) (odd : Odd k) (r : I → ℕ) (b : J → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ j, 1 ≤ b j) (tot : (∑ i, r i) + ∑ j, b j = k)
    (A : S → H → ℕ) (B : I → H → ℕ) (src : S → J)
    (ha : ∀ s, size (A s) = (k:ℝ) - b (src s))
    (ht : ∀ i, size (B i) = (k:ℝ) - r i)
    (passes : ∀ i, Pass A (B i)) (u : X → H → ℝ) (hu : ∀ x a, 0 ≤ u x a)
    (l2 : ∀ a, ∑ x, (u x a)^2 ≤ 1)
    (T : I → ℝ) (U : J → ℝ) (hT : ∀ i, -T i ≤ ∑ x, monoTerm (B i) (u x))
    (hU : ∀ j, 0 ≤ U j) (heq : ∀ s, (∑ x, monoTerm (A s) (u x)) = U (src s))
    {m : ℝ} (hm : 0 ≤ m) (h1 : m ≤ 1) : 0 ≤ gap k r b m T U := by
  let C := ∑ j, b j
  let P := ∑ j, E m (b j) * U j
  have pc (j : J) : 0 ≤ E m (b j) * U j := mul_nonneg (ep hm _).le (hU j)
  have pn : 0 ≤ P := sum_nonneg fun j _ => pc j
  have rn := sub_nonneg.mpr (bias hm k).1
  have sc (s : S) : E m (b (src s)) * (∑ x, monoTerm (A s) (u x)) ≤ P := by
    rw [heq]
    exact single_le_sum (fun j _ => pc j) (mem_univ _)
  have hb' (s : S) : 1 ≤ b (src s) ∧ b (src s) ≤ C :=
    ⟨hb _,single_le_sum (fun j _ => Nat.zero_le (b j)) (mem_univ _)⟩
  cases isEmpty_or_nonempty I with
  | inl hi =>
    unfold gap
    rw [show (∑ i, D m (r i) * T i) = 0 from sum_of_isEmpty _,add_zero]
    exact add_nonneg rn pn
  | inr hi =>
    have pos : 0 < ∑ i, r i := by
      obtain ⟨i⟩ := hi
      exact (hr i).trans (single_le_sum (fun j _ => Nat.zero_le (r j)) (mem_univ _))
    have hc : C < k := by unfold C; omega
    have each (i : I) := targetCost (passes i) hm h1 odd hc.le
      (fun s => b (src s)) hb' ha (ht i) u hu l2 sc (T i) (hT i)
    have h := sum_le_sum (s := univ) (fun i _ => each i)
    have ht' : (∑ i, (r i:ℝ)) + C = k := by exact_mod_cast tot
    rw [← mul_sum,sum_neg_distrib,← sum_mul,show (∑ i, (r i:ℝ)) = k - (C:ℝ) by linarith] at h
    have le := le_of_mul_le_mul_left h (sub_pos.mpr (show (C:ℝ) < k by exact_mod_cast hc))
    exact neg_le_iff_add_nonneg.mp le
end F16
