import PhaseLift
noncomputable section
namespace Two
open Finset F16
open scoped ComplexConjugate
variable {p k : ℕ} [Fact p.Prime]
def trial (z : H p → ℂ) (x : V p 1) : ℝ := totalY (fun a => (wave (phase z) a).re) x
def coeffPhase (M : Mat p k) (j : J M) (z : H p → ℂ) : ℝ :=
  ∑ x : Ax p 1, rad p ^ (A M j).len * (term ((twist x.2).apply (A M j)) z).re

lemma trial_bound (hp : 2 < p) (z : H p → ℂ) (hz : ∀ a, ‖z a‖ = 1)
    {t : ℝ} (ht : 0 ≤ t) (h1 : t ≤ 1) (x : V p 1) :
    |t * trial z x| ≤ 1 := by
  rw [abs_mul,abs_of_nonneg ht]
  apply (mul_le_of_le_one_left (abs_nonneg _) h1).trans
  simpa [trial,totalY] using phase_bounded hp z hz (x 0)

lemma term_scale (T : Table (H p)) (z : H p → ℂ) (t : ℝ) :
    (term T (fun a => t * z a)).re = t ^ T.len * (term T z).re := by
  have he : term T (fun a => t * z a) = ((t ^ T.len : ℝ) : ℂ) * term T z := by
    rw [Complex.ofReal_pow]
    unfold term Table.len Table.count
    rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
    apply prod_congr rfl
    intro a _
    simp only [map_mul,Complex.conj_ofReal,mul_pow,pow_add]
    ring
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem trial_score (M : Mat p k) (h : Admissible M) (z : H p → ℂ) (t : ℝ) :
    score (enum M 1) (fun x => t * trial z x) =
    ∑ j, t ^ (A M j).len * coeffPhase M j z := by
  let R := axisFrame p 1
  let c := fun a : Ax p 1 => (t:ℂ) * phase z a.2
  have hr (y : V p 1) : ((t * trial z y : ℝ) : ℂ) =
      ((0:ℝ):ℂ) + ∑ a, c a * ch (R.e (some a)) y := by
    rw [Complex.ofReal_mul,Complex.ofReal_zero,zero_add]
    unfold trial
    rw [wave_recon (phase z) (phase_conj h.primeOdd z),mul_sum]
    exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
  have hc (x : Ax p 1) (a : H p) : c (R.neg x a) = conj (c (R.pos x a)) := by
    change (t:ℂ) * phase z (x.2 * -rep a) = conj ((t:ℂ) * phase z (x.2 * rep a))
    rw [mul_neg,phase_conj h.primeOdd,map_mul,Complex.conj_ofReal]
  have eq := row_gap (enum M 1) h.odd (ri M) (bj M) (A M) (B M)
    (evenA h.primeOdd M h.odd) (oddB h.primeOdd M h.odd)
    (fun a => ch (R.e a)) R.pos R.neg (R.split h.primeOdd M h.rank h.nz)
    (fun _ => ch_zero _) _ 0 c hr hc
  rw [eq]
  have e (n : ℕ) : E 0 n = 1 := by norm_num [E]
  have f (n : ℕ) : D 0 n = 0 := by norm_num [D]
  simp only [gap,e,f,one_mul,zero_mul,sum_const_zero,sub_self,zero_add,add_zero]
  apply sum_congr rfl
  intro j _
  unfold coeffPhase moment
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  exact (term_scale (A M j) (fun a => phase z (x.2 * rep a)) t).trans
    (congrArg (fun b => t ^ (A M j).len * b) (phase_term x.2 (A M j) z))
end Two
