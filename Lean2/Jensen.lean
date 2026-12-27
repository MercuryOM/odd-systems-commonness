import Bias
noncomputable section
namespace F16
open Finset Real
variable {m : ℝ}
lemma slope (hm : 0 ≤ m) (h1 : m ≤ 1) :
    Monotone (fun n : ℕ => log (E m (n+1)) - log (E m n)) := by
  apply monotone_nat_of_le_succ
  intro n
  have h : E m (n+1) * E m (n+1) ≤ E m (n+1+1) * E m n := by
    have hn : 0 ≤ (1+m)^n * (1-m)^n * m^2 :=
      mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr h1) _)) (sq_nonneg _)
    unfold E
    simp only [pow_succ]
    linarith
  have hl := Real.log_le_log (mul_pos (ep hm _) (ep hm _)) h
  rw [log_mul (ep hm _).ne' (ep hm _).ne', log_mul (ep hm _).ne' (ep hm _).ne'] at hl

  linarith

lemma support (f : ℕ → ℝ) (hf : Monotone fun n => f (n+1) - f n) (c r : ℕ) :
    f c + (r - (c:ℝ)) * (f (c+1) - f c) ≤ f r := by
  rcases le_total c r with h|h
  · induction r, h using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have aux : f (c+1) - f c ≤ f (n+1) - f n := hf hn
      rw [Nat.cast_succ]
      linarith
  · suffices ∀ n : ℕ, r ≤ n → n ≤ c →
        f n + (r - (n:ℝ)) * (f (c+1) - f c) ≤ f r from this c h le_rfl
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      intro hc
      have hnc : n ≤ c := by omega
      have aux : f (n+1) - f n ≤ f (c+1) - f c := hf hnc
      rw [Nat.cast_succ]
      linarith [ih hnc]

variable {S : Type*} [Fintype S]
lemma coeffMean (hm : 0 ≤ m) (h1 : m ≤ 1) (w : S → ℝ) (hw : ∀ s, 0 ≤ w s)
    (hw1 : ∑ s, w s = 1) (r : S → ℕ) (c : ℕ) (hc : (c:ℝ) ≤ ∑ s, w s * r s) :
    E m c ≤ ∏ s, (E m (r s)) ^ w s := by
  have hp (s : S) : 0 < E m (r s) ^ w s := rpow_pos_of_pos (ep hm _) _
  rw [← log_le_log_iff (ep hm _) (prod_pos fun s _ => hp s),log_prod (fun s _ => (hp s).ne')]
  let L := fun n => log (E m n)
  let a := L (c+1) - L c
  have ha : 0 ≤ a := sub_nonneg.mpr (log_le_log (ep hm c) (by
    rw [E_succ]
    exact le_add_of_nonneg_right (mul_nonneg hm (bias hm c).2)))
  calc
    _ ≤ L c + ((∑ s, w s * r s) - c) * a :=
      le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hc) ha)
    _ = ∑ s, w s * (L c + (r s - (c:ℝ)) * a) := by
      simp only [mul_add, ← mul_assoc, mul_sub, sum_add_distrib, sum_sub_distrib, ← sum_mul, hw1]
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro s _
      rw [log_rpow (ep hm _)]
      exact mul_le_mul_of_nonneg_left (support L (slope hm h1) c (r s)) (hw s)
end F16
