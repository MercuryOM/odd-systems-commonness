import Model
import Pairing
import Example
noncomputable section
namespace F16
open Finset
variable {H I J Y : Type} [Fintype H] [Group H] [Fintype I] [Fintype J] [Fintype Y]
variable {Ω : ℕ → Type} [∀ d, Fintype (Ω d)] [Nonempty Y] [∀ d, Nonempty (Ω d)] {k : ℕ}
variable (L : ∀ d, Ω d → Fin k → (Fin d → Y))
variable (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H)

theorem model_failure (odd : Odd k) (evenA : ∀ j, Even (A j).len)
    (oddB : ∀ i, Odd (B i).len) (hu : ∀ d, 0 < d → UniformCols (L d))
    (sparse : SparseModel L r b A B) (i : I) (hi : 1 ≤ r i) (len : 3 ≤ size (B i).count)
    (fail : ¬ Pass (translated A) (B i).count) :
    ∃ d, 0 < d ∧ ¬ RandomBound (L d) := by
  obtain ⟨d,hd,g,hg,neg⟩ := failure_witness L r b A B hu
    (expand_sparse L r b A B odd evenA oddB sparse) oddB i hi fail len
  exact ⟨d,hd,fun h => neg.not_ge ((common_iff_random _).mpr h g hg)⟩

theorem unique_model_iff (b₀ : Unit → ℕ) (A₀ : Unit → Table H) (odd : Odd k)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ j, 1 ≤ b₀ j) (tot : (∑ i, r i) + ∑ j, b₀ j = k)
    (ha : ∀ j, size (A₀ j).count = (k:ℝ) - b₀ j)
    (ht : ∀ i, size (B i).count = (k:ℝ) - r i)
    (oddB : ∀ i, Odd (B i).len) (len : ∀ i, 3 ≤ size (B i).count)
    (hu : ∀ d, 0 < d → UniformCols (L d))
    (full : FullModel L r b₀ A₀ B) (sparse : SparseModel L r b₀ A₀ B)
    {X : Type} [Fintype X] [Nonempty X] (tw : Unit × X → Twist H)
    (w : Unit × X → ℝ) (hw : ∀ i, 0 < w i)
    (phase : ∀ z : H → ℂ, (∀ a, ‖z a‖ = 1) → ∃ g, (∀ x, |g x| ≤ 1) ∧
      score (L 1) g = ∑ i, w i * (term ((tw i).apply (A₀ i.1)) z).re) :
    (∀ d, 0 < d → RandomBound (L d)) ↔
      (A₀ ()).Paired ∧ ∀ i, Pass (translated A₀) (B i).count := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := phase_obstruction (L 1) A₀ tw w hw phase
      ((common_iff_random _).mpr (h 1 Nat.zero_lt_one))
    exact ⟨hj,(model_iff L r b₀ A₀ B odd hr hb tot ha ht oddB len (fun _ => hj) hu full sparse).mp h⟩
  · rintro ⟨hp,h⟩
    exact (model_iff L r b₀ A₀ B odd hr hb tot ha ht oddB len (fun _ => hp) hu full sparse).mpr h
end F16
