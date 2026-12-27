import Mathlib.Analysis.MeanInequalities
noncomputable section
namespace F16
open Finset Real
variable {Y : Type} [Fintype Y]

def avg (f : Y → ℝ) := (∑ y, f y) / Fintype.card Y
lemma avg_le {f g : Y → ℝ} (h : ∀ y, f y ≤ g y) : avg f ≤ avg g :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)
lemma avg_add (f g : Y → ℝ) : avg (fun x => f x + g x) = avg f + avg g := by
  simp [avg,sum_add_distrib,add_div]
lemma avg_mul (a : ℝ) (f : Y → ℝ) : avg (fun x => a * f x) = a * avg f := by
  simp [avg,← mul_sum, mul_div_assoc]
lemma avg_const [Nonempty Y] (a : ℝ) : avg (fun _ : Y => a) = a := by
  simp [avg,mul_div_cancel_left₀ _ (show (Fintype.card Y:ℝ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)]

def totalY (Y₀ : Y → ℝ) {d : ℕ} (x : Fin d → Y) := ∑ i, Y₀ (x i)

lemma mgf_product (f : Y → ℝ) (s : ℝ) (d : ℕ) :
    avg (fun x : Fin d → Y => exp (s * totalY f x)) = (avg fun y => exp (s * f y))^d := by
  unfold avg totalY
  rw [div_pow,Fintype.sum_pow]
  simp [mul_sum,Real.exp_sum]

lemma mgf_bound [Nonempty Y] {f : Y → ℝ} (center : avg f = 0) {s : ℝ}
    {n d : ℕ} (hn : 1 ≤ (n:ℝ)) (hd : d ≤ n)
    (cap : ∀ y, (s*f y)^2 ≤ 1/(n:ℝ)) :
    avg (fun x : Fin d → Y => exp (s * totalY f x)) ≤ exp 1 := by
  have hpos : 0 < (n:ℝ) := by linarith
  have bound : avg (fun y => exp (s*f y)) ≤ exp (1/(n:ℝ)) := by
    calc
      _ ≤ avg (fun y => s * f y + exp (1/(n:ℝ))) := by
        apply avg_le
        intro y
        have hsq := (cap y).trans (one_div_le_one_div_of_le zero_lt_one hn)
        have hy : |s*f y| ≤ 1 := by nlinarith [sq_abs (s*f y)]
        linarith [(abs_le.mp (abs_exp_sub_one_sub_id_le hy)).2,cap y,add_one_le_exp (1/(n:ℝ))]
      _ = _ := by rw [avg_add,avg_mul,center,avg_const,mul_zero,zero_add]
  rw [mgf_product]
  have nn : 0 ≤ avg (fun y => exp (s * f y)) :=
    div_nonneg (sum_nonneg fun _ _ => (exp_pos _).le) (by positivity)
  apply (pow_le_pow_left₀ nn bound d).trans
  rw [← exp_natCast_mul,exp_le_exp]
  have hdn : (d:ℝ) ≤ n := by exact_mod_cast hd
  rw [← mul_div_assoc,div_le_iff₀ hpos]
  linarith

def bad (a : ℝ) : ℝ := if 1 < |a| then 1 else 0

lemma tail_bound [Nonempty Y] {f : Y → ℝ} (center : avg f = 0) {s m : ℝ}
    (hs : 0 ≤ s) (hm : |m| ≤ 1/2)
    {n d : ℕ} (hn : 1 ≤ (n:ℝ)) (hd : d ≤ n)
    (cap : ∀ y, (s*f y)^2 ≤ 1/(n:ℝ)) :
    avg (fun x : Fin d → Y => bad (m + totalY f x)) ≤
      exp (-(1/2)*s) * (exp 1 + exp 1) := by
  have pt (u : ℝ) : bad (m+u) ≤ exp (-(1/2)*s) * (exp (s*u)+exp (-s*u)) := by
    unfold bad
    split_ifs with h
    · rw [mul_add,← exp_add,← exp_add]
      rcases lt_abs.mp h with h|h
      · have a : 0 ≤ -(1/2)*s + s*u := by nlinarith [(abs_le.mp hm).2]
        exact (one_le_exp_iff.mpr a).trans (le_add_of_nonneg_right (exp_pos _).le)
      · have a : 0 ≤ -(1/2)*s + -s*u := by nlinarith [(abs_le.mp hm).1]
        exact (one_le_exp_iff.mpr a).trans (le_add_of_nonneg_left (exp_pos _).le)
    · positivity
  apply (avg_le fun x : Fin d → Y => pt (totalY f x)).trans
  rw [avg_mul,avg_add]
  exact mul_le_mul_of_nonneg_left (add_le_add (mgf_bound center hn hd cap)
    (mgf_bound center hn hd (s := -s) (fun y => by simpa using cap y))) (exp_pos _).le
end F16
