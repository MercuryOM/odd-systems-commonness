import Parseval
noncomputable section
namespace F16
open Finset Filter
open scoped ComplexConjugate
variable {H I J Y : Type} [Fintype H] [Group H] [Fintype I] [Fintype J] [Fintype Y]
variable {Ω : ℕ → Type} [∀ d, Fintype (Ω d)] {k : ℕ}
variable (L : ∀ d, Ω d → Fin k → (Fin d → Y))
variable (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H)

/-- A full basis for each dimension. The two index maps select opposite frequencies. -/
def FullModel := ∀ d, 0 < d →
  ∃ (F : Type) (_ : Fintype F) (χ : Option F → (Fin d → Y) → ℂ) (p q : F → H → F),
    SplitRows (L d) χ p q r b A B ∧ Orthogonal χ ∧ (∀ a y, ‖χ a y‖ = 1) ∧
    (∀ y, χ none y = 1) ∧ (∀ a, Function.Bijective (fun x => p x a)) ∧
    ∀ g : (Fin d → Y) → ℝ, ∃ (m : ℝ) (c : F → ℂ),
    (∀ y, (g y : ℂ) = m + ∑ a, c a * χ (some a) y) ∧
    (∀ x a, c (q x a) = conj (c (p x a))) ∧ IsShift (fun x a => c (p x a))

/-- Restrict the basis to axes. Repeated sign classes can be indexed by n=2d. -/
def SparseModel := ∀ v : H → ℝ, (∀ a, 1/2 < v a) →
  ∃ᶠ n : ℕ in atTop, ∃ (d : ℕ) (f : Y → ℝ), 0 < d ∧ d ≤ n ∧ avg f = 0 ∧
    (∀ y, |f y| ≤ 2 * ∑ a, (n:ℝ)^(-v a)) ∧
    ∃ (F : Type) (_ : Fintype F) (χ : Option F → (Fin d → Y) → ℂ)
      (p q : (Fin n × H) → H → F) (c : F → ℂ),
    SplitRows (L d) χ p q r b A B ∧ (∀ y, χ none y = 1) ∧
    (∀ y : Fin d → Y, (totalY f y : ℂ) = ∑ a, c a * χ (some a) y) ∧
    (∀ x a, c (q x a) = conj (c (p x a))) ∧ (∀ x a, c (p x a) = axis n v x a)

variable [Nonempty Y] [∀ d, Nonempty (Ω d)]

lemma expand_full (odd : Odd k) (evenA : ∀ j, Even (A j).len) (oddB : ∀ i, Odd (B i).len)
    (h : FullModel L r b A B) : Expansion L r b A B := by
  intro d hd g hg
  obtain ⟨F,inst,χ,p,q,sp,orth,un,unit,bij,hc⟩ := h d hd
  obtain ⟨m,c,rec',conj',hz⟩ := hc g
  obtain ⟨hm,he⟩ := energy χ orth un unit g m c rec' hg
  refine ⟨F,inst,fun x a => c (p x a),m,hm,hz,fun a => ?_,
    row_gap (L d) odd r b A B evenA oddB χ p q sp unit g m c rec' conj'⟩
  have hh : (∑ x, ‖c (p x a)‖^2) = ∑ x, ‖c x‖^2 :=
    Fintype.sum_equiv (Equiv.ofBijective _ (bij a)) _ _ (fun _ => rfl)
  simpa only [hh] using he

omit [Nonempty Y] in
lemma expand_sparse (odd : Odd k) (evenA : ∀ j, Even (A j).len) (oddB : ∀ i, Odd (B i).len)
    (h : SparseModel L r b A B) : AxisFormula L r b A B := by
  intro v M hv _
  apply (h v hv).mono
  rintro n ⟨d,f,hd,hdn,center,hf,F,inst,χ,p,q,c,sp,unit,rec',conj',eq⟩
  refine ⟨d,f,hd,hdn,center,hf,?_⟩
  have hrow := row_gap (L d) odd r b A B evenA oddB χ p q sp unit
    (fun y => drift k M n + totalY f y) (drift k M n) c
    (fun y => by rw [Complex.ofReal_add,rec']) conj'
  simp_rw [eq] at hrow
  exact hrow

omit [Fintype Y] [Nonempty Y] in
lemma all_random : (∀ d, 0 < d → RandomBound (L d)) ↔ AllCommon L := by
  simp only [AllCommon,common_iff_random]

theorem model_iff (odd : Odd k)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ j, 1 ≤ b j) (tot : (∑ i, r i) + ∑ j, b j = k)
    (ha : ∀ j, size (A j).count = (k:ℝ) - b j)
    (ht : ∀ i, size (B i).count = (k:ℝ) - r i)
    (oddB : ∀ i, Odd (B i).len) (len : ∀ i, 3 ≤ size (B i).count)
    (paired : ∀ j, (A j).Paired) (hu : ∀ d, 0 < d → UniformCols (L d))
    (full : FullModel L r b A B) (sparse : SparseModel L r b A B) :
    (∀ d, 0 < d → RandomBound (L d)) ↔ ∀ i, Pass (translated A) (B i).count := by
  have evenA (j : J) : Even (A j).len := by
    refine ⟨∑ a, (A j).minus a,?_⟩
    simp [Table.len,Table.count,paired j _,sum_add_distrib]
  exact (all_random L).trans (common_iff_of_formulas L r b A B odd hr hb tot ha ht oddB len paired hu
    (expand_full L r b A B odd evenA oddB full) (expand_sparse L r b A B odd evenA oddB sparse))
end F16
