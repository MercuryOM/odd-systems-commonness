import Boundary
noncomputable section
namespace F16
open Finset
open scoped ComplexConjugate
variable {H F G Ω X I J : Type} [Fintype H] [Fintype F] [Fintype Ω]
  [Fintype X] [Fintype I] [Fintype J] {k : ℕ}

def kernel (L : Ω → Fin k → G) (χ : Option F → G → ℂ) (p : Fin k → Option F) :=
  (∑ y, ∏ i, χ (p i) (L y i)) / (Fintype.card Ω : ℂ)

def contraction (L : Ω → Fin k → G) (χ : Option F → G → ℂ) (w : Option F → ℂ) :=
  ∑ p : Fin k → Option F, kernel L χ p * ∏ i, w (p i)

theorem density_transform (L : Ω → Fin k → G) (χ : Option F → G → ℂ)
    (f : G → ℝ) (w : Option F → ℂ) (hf : ∀ y, (f y : ℂ) = ∑ a, w a * χ a y) :
    (density L f : ℂ) = contraction L χ w := by
  unfold density avg contraction kernel
  simp only [Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_prod,Complex.ofReal_natCast,hf]
  simp_rw [Fintype.prod_sum (κ := fun _ : Fin k => Option F)
    (fun i a => w a * χ a (L _ i))]
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro p _
  simp_rw [prod_mul_distrib]
  rw [← mul_sum,div_mul_eq_mul_div,mul_comm]

def slice (T : Table H) (p q : H → F) (c : F → ℂ) :=
  ∏ a, (c (p a)) ^ T.plus a * (c (q a)) ^ T.minus a

def coeff (m : ℝ) (c : F → ℂ) : Option F → ℂ
  | none => m
  | some a => c a

/-- The contraction splits into the zero tuple, full-support tuples, and the
two lists of proper supports. This condition concerns all coefficient vectors. -/
def SplitRows (L : Ω → Fin k → G) (χ : Option F → G → ℂ)
    (p q : X → H → F) (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H) :=
  ∃ full : (F → ℂ) → ℂ, (∀ c, full (-c) = (-1:ℂ)^k * full c) ∧
    ∀ (m : ℝ) (c : F → ℂ), contraction L χ (coeff m c) =
      (m:ℂ)^k + full c +
        (∑ j, (m:ℂ)^(b j) * ∑ x, slice (A j) (p x) (q x) c) +
        (∑ i, (m:ℂ)^(r i) * ∑ x, slice (B i) (p x) (q x) c)

omit [Fintype F] in
lemma slice_neg (T : Table H) (p q : H → F) (c : F → ℂ) :
    slice T p q (-c) = (-1:ℂ)^T.len * slice T p q c := by
  unfold slice Table.len Table.count
  rw [← prod_pow_eq_pow_sum,← prod_mul_distrib]
  apply prod_congr rfl
  intro a _
  rw [Pi.neg_apply,Pi.neg_apply,neg_pow,neg_pow (c (q a)),pow_add]
  ring

omit [Fintype F] in
lemma sum_slice (T : Table H) (p q : X → H → F) (c : F → ℂ)
    (hc : ∀ x a, c (q x a) = conj (c (p x a))) :
    (∑ x, slice T (p x) (q x) c).re = moment T (fun x a => c (p x a)) := by
  simp only [Complex.re_sum,slice,hc,moment,term]

lemma score_eq [Nonempty Ω] (L : Ω → Fin k → G) (g : G → ℝ) :
    score L g = (density L (fun x => 1+g x) + density L (fun x => 1-g x))/2-1 := by
  unfold score density pairScore
  simp only [sub_eq_add_neg,div_eq_inv_mul]
  rw [avg_add,avg_mul,avg_add,avg_const]

omit [Fintype F] in
lemma re_terms {J : Type} [Fintype J] (m : ℝ) (b : J → ℕ) (c : J → ℂ) :
    (∑ j, (m:ℂ)^(b j) * c j).re = ∑ j, m^(b j) * (c j).re := by
  simp [Complex.re_sum,← Complex.ofReal_pow]

theorem row_gap [Nonempty Ω] (L : Ω → Fin k → G) (odd : Odd k)
    (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H)
    (evenA : ∀ j, Even (A j).len) (oddB : ∀ i, Odd (B i).len)
    (χ : Option F → G → ℂ) (p q : X → H → F) (split : SplitRows L χ p q r b A B)
    (unit : ∀ y, χ none y = 1) (g : G → ℝ) (m : ℝ) (c : F → ℂ)
    (recon : ∀ y, (g y : ℂ) = m + ∑ a, c a * χ (some a) y)
    (hc : ∀ x a, c (q x a) = conj (c (p x a))) :
    score L g = gap k r b m (fun i => moment (B i) (fun x a => c (p x a)))
      (fun j => moment (A j) (fun x a => c (p x a))) := by
  obtain ⟨full,hom,he⟩ := split
  have hp := (density_transform L χ (fun x => 1+g x) (coeff (1+m) c)
    (fun y => by simp [Fintype.sum_option,coeff,unit,recon,add_assoc])).trans (he _ _)
  have hn := (density_transform L χ (fun x => 1-g x) (coeff (1-m) (-c))
    (fun y => by simp [Fintype.sum_option,coeff,unit,recon,sum_neg_distrib]; ring)).trans (he _ _)
  rw [hom,odd.neg_one_pow,neg_one_mul] at hn
  have plus (j : J) (x : X) : slice (A j) (p x) (q x) (-c) = slice (A j) (p x) (q x) c := by
    rw [slice_neg,(evenA j).neg_one_pow,one_mul]
  have minus (i : I) (x : X) : slice (B i) (p x) (q x) (-c) = -slice (B i) (p x) (q x) c := by
    rw [slice_neg,(oddB i).neg_one_pow,neg_one_mul]
  simp_rw [plus,minus,sum_neg_distrib] at hn
  have hpr := congrArg Complex.re hp
  have hnr := congrArg Complex.re hn
  simp only [Complex.ofReal_re,Complex.add_re,Complex.neg_re,re_terms, sum_slice _ _ _ c hc] at hpr hnr
  simp only [← Complex.ofReal_pow,Complex.ofReal_re] at hpr hnr
  rw [score_eq,hpr,hnr]
  unfold gap E D
  simp only [div_mul_eq_mul_div,add_mul,sub_mul,← sum_div,sum_add_distrib,sum_sub_distrib,mul_neg,sum_neg_distrib]
  ring
end F16
