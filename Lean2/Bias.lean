import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace F16
open Finset
def E (m : ℝ) (r : ℕ) := ((1 + m)^r + (1 - m)^r) / 2
def D (m : ℝ) (r : ℕ) := ((1 + m)^r - (1 - m)^r) / 2
variable {m : ℝ}

lemma E_succ (n : ℕ) : E m (n+1) = E m n + m * D m n := by
  unfold E D
  rw [pow_succ, pow_succ]
  ring

lemma D_succ (n : ℕ) : D m (n+1) = D m n + m * E m n := by
  unfold E D
  rw [pow_succ, pow_succ]
  ring

lemma bias (hm : 0 ≤ m) (n : ℕ) : 1 ≤ E m n ∧ 0 ≤ D m n := by
  induction n with
  | zero => norm_num [E,D]
  | succ n ih =>
    rw [E_succ,D_succ]
    constructor
    · exact ih.1.trans (le_add_of_nonneg_right (mul_nonneg hm ih.2))
    · exact add_nonneg ih.2 (mul_nonneg hm (zero_le_one.trans ih.1))

lemma ep (hm : 0 ≤ m) (n : ℕ) : 0 < E m n := lt_of_lt_of_le zero_lt_one (bias hm n).1

lemma D_upper (hm : 0 ≤ m) (n : ℕ) : D m n ≤ n * (m * E m n) := by
  induction n with
  | zero => simp [D]
  | succ n ih =>
    rw [D_succ, E_succ, Nat.cast_succ, add_mul, one_mul]
    exact (add_le_add_left ih _).trans (by
      have he : E m n ≤ E m n + m * D m n := le_add_of_nonneg_right (mul_nonneg hm (bias hm n).2)
      gcongr)

lemma D_ratio (hm : 0 ≤ m) {a b : ℕ} (hab : a ≤ b) :
    (b:ℝ) * D m a ≤ a * D m b := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b h ih =>
    rw [Nat.cast_succ, D_succ, add_mul, one_mul, mul_add]
    apply add_le_add ih
    have he : Monotone (E m) := monotone_nat_of_le_succ fun n => by
      rw [E_succ]
      exact le_add_of_nonneg_right (mul_nonneg hm (bias hm n).2)
    exact (D_upper hm a).trans (by gcongr; exact he h)

lemma identity (m : ℝ) (h c : ℕ) :
    (E m (2*h+c)-1)*E m c - ((D m (h+c))^2 - (D m c)^2) =
    (1-m^2)^c * ((E m h)^2-1) + E m c * (E m c-1) := by
  have eq : 1-m^2 = (1+m)*(1-m) := by ring
  unfold E D
  rw [eq, mul_pow]
  simp only [two_mul, pow_add]
  ring

lemma budget (hm : 0 ≤ m) (h1 : m ≤ 1) {h c r : ℕ} (hr : r ≤ h+c) :
    ((h:ℝ) * D m r)^2 ≤ (r:ℝ)^2 * ((E m (2*h+c)-1)*E m c) := by
  let q := h+c
  have e := identity m h c
  have hnon : 0 ≤ 1-m^2 := by nlinarith
  have he : 0 ≤ (E m h)^2-1 := by nlinarith [(bias hm h).1]
  have hi : (D m q)^2 - (D m c)^2 ≤ (E m (2*h+c)-1)*E m c :=
    sub_nonneg.mp (e.symm ▸ (show 0 ≤ (1-m^2)^c * ((E m h)^2-1) + E m c * (E m c-1) from
      add_nonneg (mul_nonneg (pow_nonneg hnon _) he)
        (mul_nonneg (ep hm c).le (sub_nonneg.mpr (bias hm c).1))))
  have hq : (q:ℝ) = h + (c:ℝ) := by simp [q]
  have hcq : D m c ≤ D m q := by
    have hd : Monotone (D m) := monotone_nat_of_le_succ fun n => by
      rw [D_succ]
      exact le_add_of_nonneg_right (mul_nonneg hm (ep hm n).le)
    exact hd (Nat.le_add_left ..)
  have aux : (h:ℝ) * D m r ≤ r * (D m q - D m c) := by
    by_cases h0 : q = 0
    · have hh : h = 0 := by omega
      have cc : c = 0 := by omega
      simp [hh,cc,h0]
    apply le_of_mul_le_mul_left _ (show 0 < (q:ℝ) by positivity)
    have hcr := D_ratio hm (show c ≤ q by omega)
    have hrq := D_ratio hm (show r ≤ q from hr)
    have hdiff : (h:ℝ) * D m q ≤ q * (D m q - D m c) := by
      rw [hq] at hcr ⊢
      linarith
    linarith [mul_le_mul_of_nonneg_left hrq (Nat.cast_nonneg (α := ℝ) h),
      mul_le_mul_of_nonneg_left hdiff (Nat.cast_nonneg (α := ℝ) r)]
  calc
    _ ≤ ((r:ℝ)*(D m q-D m c))^2 := pow_le_pow_left₀ (mul_nonneg (by positivity) (bias hm r).2) aux _
    _ = (r:ℝ)^2 * (D m q-D m c)^2 := mul_pow .. 
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      nlinarith [mul_nonneg (bias hm c).2 (sub_nonneg.mpr hcq)]

end F16
