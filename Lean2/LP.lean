import Mathlib.Analysis.MeanInequalities
noncomputable section
namespace F16
open Finset
variable {S H : Type*} [Fintype S] [Fintype H]
def size (B : H → ℕ) : ℝ := ∑ a, (B a : ℝ)

structure Fits (A : S → H → ℕ) (B : H → ℕ) (w : S → ℝ) : Prop where
  nn : ∀ s, 0 ≤ w s
  total : ∑ s, w s = 1
  cap : ∀ a, ∑ s, w s * A s a ≤ 2 * (B a : ℝ)
  deg : ∑ s, w s * size (A s) ≤ 2 * size B - 2

def Pass (A : S → H → ℕ) (B : H → ℕ) : Prop := ∃ w, Fits A B w

def slack (A : S → H → ℕ) (B : H → ℕ) (w : S → ℝ) (a : H) : ℝ :=
  2 * (B a : ℝ) - ∑ s, w s * A s a

variable {A : S → H → ℕ} {B : H → ℕ} {w : S → ℝ}

lemma Fits.slack_sum (p : Fits A B w) : 2 ≤ ∑ a, slack A B w a := by
  unfold slack
  rw [sum_sub_distrib, ← mul_sum, sum_comm (f := fun a s => w s * A s a)]
  simp only [← mul_sum]
  have d := p.deg
  unfold size at d
  linarith

lemma Fits.average (p : Fits A B w) (k r : ℕ) (b : S → ℕ)
    (hs : ∀ s, size (A s) = (k:ℝ) - b s) (ht : size B = (k:ℝ) - r) :
    2 * (r:ℝ) - k + 2 ≤ ∑ s, w s * b s := by
  have d := p.deg
  simp only [hs, ht, mul_sub, sum_sub_distrib, ← sum_mul, p.total] at d
  linarith
end F16
