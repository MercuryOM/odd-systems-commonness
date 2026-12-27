import Aggregate
import Mathlib.Analysis.Complex.Basic
noncomputable section
namespace F16
open Finset
open scoped ComplexConjugate

structure Table (H : Type*) where
  plus : H → ℕ
  minus : H → ℕ

variable {I J H X : Type*} [Fintype I] [Fintype J] [Fintype H] [Fintype X]

def Table.count (B : Table H) (a : H) := B.plus a + B.minus a
def Table.Paired (B : Table H) := ∀ a, B.plus a = B.minus a
def term (B : Table H) (z : H → ℂ) :=
  ∏ a, z a ^ B.plus a * (conj (z a)) ^ B.minus a
def moment (B : Table H) (z : X → H → ℂ) := ∑ x, (term B (z x)).re

lemma norm_term (B : Table H) (z : H → ℂ) :
    ‖term B z‖ = monoTerm B.count (fun a => ‖z a‖) := by
  simp [term,monoTerm,Table.count,norm_prod,pow_add]

lemma paired_term (B : Table H) (hp : B.Paired) (z : H → ℂ) :
    term B z = (monoTerm B.count (fun a => ‖z a‖) : ℂ) := by
  unfold term monoTerm
  rw [Complex.ofReal_prod]
  apply prod_congr rfl
  intro a _
  rw [Table.count, ← hp a, ← mul_pow, Complex.mul_conj', ← two_mul, pow_mul]
  simp

lemma moment_le (B : Table H) (z : X → H → ℂ) :
    |moment B z| ≤ ∑ x, monoTerm B.count (fun a => ‖z x a‖) := by
  apply (abs_sum_le_sum_abs ..).trans
  exact sum_le_sum fun x _ => (Complex.abs_re_le_norm _).trans_eq (norm_term B (z x))

variable [Group H]
def translated (A : J → Table H) (s : J × H) (a : H) := (A s.1).count (s.2 * a)

omit [Fintype J] in
lemma size_translated (A : J → Table H) (s : J × H) :
    size (translated A s) = size (A s.1).count :=
  Fintype.sum_equiv (Equiv.mulLeft s.2) _ _ (fun _ => rfl)

def IsShift (z : X → H → ℂ) := ∀ t : H, ∃ e : Equiv.Perm X,
  ∀ x a, ‖z x a‖ = ‖z (e x) (t * a)‖

omit [Fintype J] in
lemma shift_sum (A : J → Table H) (s : J × H) (z : X → H → ℂ) (hz : IsShift z)
    (hp : (A s.1).Paired) :
    ∑ x, monoTerm (translated A s) (fun a => ‖z x a‖) = moment (A s.1) z := by
  obtain ⟨e,he⟩ := hz s.2
  apply Fintype.sum_equiv e
  intro x
  rw [paired_term _ hp, Complex.ofReal_re]
  apply Fintype.prod_equiv (Equiv.mulLeft s.2)
  intro a
  dsimp [translated]
  rw [he x a]

theorem spectral_sufficient (k : ℕ) (odd : Odd k) (r : I → ℕ) (b : J → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ j, 1 ≤ b j) (tot : (∑ i, r i) + ∑ j, b j = k)
    (A : J → Table H) (B : I → Table H)
    (ha : ∀ j, size (A j).count = (k:ℝ) - b j)
    (ht : ∀ i, size (B i).count = (k:ℝ) - r i)
    (paired : ∀ j, (A j).Paired) (passes : ∀ i, Pass (translated A) (B i).count)
    (z : X → H → ℂ) (hz : IsShift z) (l2 : ∀ a, ∑ x, ‖z x a‖^2 ≤ 1)
    {m : ℝ} (hm : |m| ≤ 1) :
    0 ≤ gap k r b m (fun i => moment (B i) z) (fun j => moment (A j) z) := by
  let T := fun i => -|moment (B i) z|
  let U := fun j => moment (A j) z
  have un (j : J) : 0 ≤ U j := by
    apply sum_nonneg
    intro x _
    rw [paired_term _ (paired j),Complex.ofReal_re]
    exact mono_nn _ (fun a => norm_nonneg _)
  have h := aggregate k odd r b hr hb tot (translated A) (fun i => (B i).count) Prod.fst
    (fun s => (size_translated A s).trans (ha _)) ht passes (fun x a => ‖z x a‖)
    (fun _ _ => norm_nonneg _) l2 T U (fun i => by simpa [T] using moment_le (B i) z)
    un (fun s => shift_sum A s z hz (paired _)) (abs_nonneg m) hm
  have he (n : ℕ) : E |m| n = E m n := by
    rcases le_total 0 m with h'|h'
    · rw [abs_of_nonneg h']
    rw [abs_of_nonpos h']
    simp [E,sub_eq_add_neg,add_comm]
  have hd (n : ℕ) : |D m n| = D |m| n := by
    rcases le_total 0 m with h'|h'
    · rw [abs_of_nonneg h',abs_of_nonneg (bias h' n).2]
    have hn : D |m| n = - D m n := by
      rw [abs_of_nonpos h']
      unfold D
      rw [sub_neg_eq_add,← sub_eq_add_neg]
      ring
    rw [← abs_neg,← hn,abs_of_nonneg (bias (abs_nonneg m) n).2]
  apply h.trans
  unfold gap
  simp only [he,U]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro i _
  unfold T
  rw [← hd,mul_neg,← abs_mul]
  exact neg_abs_le _
end F16
