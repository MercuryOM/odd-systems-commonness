import Axes
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
noncomputable section
namespace F16
open Finset Filter Topology
variable {H J I : Type*} [Fintype H] [Fintype I] [Fintype J]
lemma bias_cap {m : ℝ} (hm : 0 ≤ m) (h1 : m ≤ 1) (n : ℕ) :
    E m n ≤ 2^n ∧ D m n ≤ m * 2^n ∧ E m n - 1 ≤ 2^n * m^2 := by
  induction n with
  | zero => norm_num [E,D]; exact ⟨hm,sq_nonneg _⟩
  | succ n ih =>
    rw [E_succ,D_succ,pow_succ]
    have mul := mul_le_mul_of_nonneg_left ih.2.1 hm
    have sq : m^2 ≤ 1 := by nlinarith
    refine ⟨?_,?_,?_⟩
    · nlinarith only [mul, ih.1, mul_le_mul_of_nonneg_right sq (show (0:ℝ) ≤ 2^n by positivity)]
    · linarith only [ih.2.1,mul_le_mul_of_nonneg_left ih.1 hm]
    · linarith only [mul,ih.2.2]

lemma D_lower {m : ℝ} (hm : 0 ≤ m) (n : ℕ) (hn : 1 ≤ n) : m ≤ D m n := by
  obtain _|n := n
  · omega
  rw [D_succ]
  exact (le_mul_of_one_le_right hm (bias hm _).1).trans (le_add_of_nonneg_left (bias hm n).2)

lemma decay {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ => (n:ℝ)^a) atTop (𝓝 0) := by
  simpa only [neg_neg,Function.comp_def] using
    (tendsto_rpow_neg_atTop (neg_pos.mpr ha)).comp tendsto_natCast_atTop_atTop

lemma vanish {a : H → ℝ} (ha : ∀ t, a t < 0) :
    Tendsto (fun n : ℕ => ∑ t, (n:ℝ)^a t) atTop (𝓝 0) := by
  simpa using tendsto_finsetSum univ (fun t _ => decay (ha t))

variable [Group H]
def excess (b : J → ℕ) (A : J → Table H) (v : H → ℝ) (M : ℝ) (n : ℕ) : ℝ :=
  ∑ j, 2^(b j) * ∑ t, (n:ℝ) ^ (2*M - 1 - weight v (A j) t)

lemma excess_zero (b : J → ℕ) (A : J → Table H) (v : H → ℝ) (M : ℝ)
    (h : ∀ s, 2*M - 1 < price v (translated A s)) :
    Tendsto (excess b A v M) atTop (𝓝 0) := by
  have aux (j : J) := (vanish (a := fun t => 2*M - 1 - weight v (A j) t)
    (fun t => sub_neg.mpr (h (j,t)))).const_mul ((2:ℝ)^b j)
  unfold excess
  simpa using tendsto_finsetSum univ (fun j _ => aux j)

lemma source_cost (b : J → ℕ) (A : J → Table H) (v : H → ℝ) (M : ℝ)
    {n : ℕ} (hn : 0 < (n:ℝ)) {m : ℝ} (hm : 0 ≤ m) (h1 : m ≤ 1) :
    (∑ j, E m (b j) * moment (A j) (axis n v)) ≤
      excess b A v M n * ((n:ℝ) ^ (1-M))^2 := by
  unfold excess
  rw [sum_mul]
  apply sum_le_sum
  intro j _
  rw [axis_eval _ hn, mul_assoc ((2:ℝ)^b j),sum_mul]
  have eq (t : H) : (n:ℝ) ^ (2*M - 1 - weight v (A j) t) * ((n:ℝ) ^ (1-M))^2 =
      (n:ℝ) ^ (1-weight v (A j) t) := by
    rw [sq,← Real.rpow_add hn,← Real.rpow_add hn]
    congr 1
    ring
  simp_rw [eq]
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sum_nonneg fun t _ => Real.rpow_nonneg hn.le _)
  have sign : (-1:ℝ)^(A j).len ≤ 1 :=
    (le_abs_self _).trans (by simp [abs_pow])
  exact (mul_le_of_le_one_right (ep hm _).le sign).trans (bias_cap hm h1 _).1

lemma target_gain (r : I → ℕ) (B : I → Table H) (v : H → ℝ) (i : I)
    (odd : ∀ j, Odd (B j).len) (hi : 1 ≤ r i)
    {n : ℕ} (hn : 0 < (n:ℝ)) {m : ℝ} (hm : 0 ≤ m) :
    (∑ j, D m (r j) * moment (B j) (axis n v)) ≤
      -(m * (n:ℝ) ^ (1-price v (B i).count)) := by
  have eq (j : I) : -(D m (r j) * moment (B j) (axis n v)) =
      D m (r j) * ∑ t, (n:ℝ) ^ (1-weight v (B j) t) := by
    rw [axis_eval _ hn,(odd j).neg_one_pow]
    ring
  apply neg_le_neg_iff.mp
  rw [neg_neg,← sum_neg_distrib]
  simp_rw [eq]
  apply le_trans _ (single_le_sum (f := fun j => D m (r j) * ∑ t, (n:ℝ) ^ (1-weight v (B j) t))
    (fun j _ => mul_nonneg (bias hm _).2 (sum_nonneg fun t _ => Real.rpow_nonneg hn.le _)) (mem_univ i))
  apply mul_le_mul (D_lower hm _ hi) _ (Real.rpow_nonneg hn.le _) (bias hm _).2
  simpa [weight] using single_le_sum (f := fun t => (n:ℝ) ^ (1-weight v (B i) t))
    (fun t _ => Real.rpow_nonneg hn.le _) (mem_univ (1:H))
end F16
