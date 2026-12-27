import LP
import Jensen
noncomputable section
namespace F16
open Finset
variable {S H X : Type*} [Fintype S] [Fintype H] [Fintype X]
def monoTerm (B : H → ℕ) (u : H → ℝ) : ℝ := ∏ a, u a ^ B a

lemma mono_nn (B : H → ℕ) {u : H → ℝ} (hu : ∀ a, 0 ≤ u a) :
    0 ≤ monoTerm B u := prod_nonneg fun a _ => pow_nonneg (hu a) _

omit [Fintype H] in
lemma power_prod (u : H → ℝ) (hu : ∀ a, 0 ≤ u a) (r : ℝ) (t : Finset H) :
    (∏ a ∈ t, u a)^r = ∏ a ∈ t, (u a)^r := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [prod_insert ha,prod_insert ha,Real.mul_rpow (hu a) (prod_nonneg fun b _ => hu b),ih]

variable {A : S → H → ℕ} {B : H → ℕ} {w : S → ℝ}
lemma splitPower (p : Fits A B w) (u : H → ℝ) (hu : ∀ a, 0 ≤ u a) :
    (monoTerm B u)^2 =
      (∏ s, (monoTerm (A s) u) ^ w s) * ∏ a, u a ^ slack A B w a := by
  unfold monoTerm
  simp_rw [power_prod (fun a => u a ^ A _ a) (fun a => pow_nonneg (hu a) _)]
  rw [prod_comm, ← prod_mul_distrib, ← prod_pow]
  apply prod_congr rfl
  intro a _
  have hn (s : S) : 0 ≤ w s * A s a := mul_nonneg (p.nn s) (by positivity)
  have step (s : S) : (u a ^ A s a) ^ w s = u a ^ (w s * A s a) := by
    rw [mul_comm, Real.rpow_natCast_mul (hu a)]
  simp_rw [step]
  unfold slack
  rw [← Real.rpow_sum_of_nonneg (hu a) (fun s _ => hn s),
      ← Real.rpow_add_of_nonneg (hu a) (sum_nonneg fun s _ => hn s) (sub_nonneg.mpr (p.cap a))]
  rw [add_sub_cancel, mul_comm, Real.rpow_natCast_mul (hu a)]
  norm_cast

lemma slackBound (d : H → ℝ) (hd : ∀ a, 0 ≤ d a) (hd2 : 2 ≤ ∑ a, d a)
    (u : X → H → ℝ) (hu : ∀ x a, 0 ≤ u x a) (l2 : ∀ a, ∑ x, (u x a)^2 ≤ 1) :
    (∑ x, ∏ a, u x a ^ d a) ≤ 1 := by
  let t := ∑ a, d a
  have ht : 0 < t := by dsimp [t]; linarith
  let v := fun a => d a / t
  have hv (a : H) : 0 ≤ v a := div_nonneg (hd a) ht.le
  have hv1 : ∑ a, v a = 1 := by unfold v; rw [← sum_div]; exact div_self ht.ne'
  have h2 (x : X) (a : H) : u x a ^ t ≤ (u x a)^2 := by
    have hsq := (single_le_sum (f := fun y => (u y a)^2)
       (fun y _ => sq_nonneg _) (mem_univ x)).trans (l2 a)
    rcases (hu x a).eq_or_lt with h|h
    · rw [← h,Real.zero_rpow ht.ne']; norm_num
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h (by nlinarith) (by norm_num; exact hd2)
  calc
    _ ≤ ∑ x, ∑ a, v a * (u x a)^2 := by
      apply sum_le_sum
      intro x _
      have he (a : H) : u x a ^ d a = (u x a ^ t) ^ v a := by
        rw [← Real.rpow_mul (hu x a), show t * v a = d a from mul_div_cancel₀ _ ht.ne']
      simp_rw [he]
      apply (Real.geom_mean_le_arith_mean_weighted univ v (fun a => u x a ^ t)
        (fun a _ => hv a) hv1 (fun a _ => Real.rpow_nonneg (hu x a) _)).trans
      exact sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h2 x a) (hv a)
    _ ≤ 1 := by
      rw [sum_comm, ← hv1]
      apply sum_le_sum
      intro a _
      rw [← mul_sum]
      exact mul_le_of_le_one_right (hv a) (l2 a)
end F16
