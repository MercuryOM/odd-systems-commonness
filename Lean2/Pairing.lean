import Phase
noncomputable section
namespace F16
open Finset
variable {H I J : Type} [Fintype H] [Group H] [Fintype I] [Fintype J]

theorem some_paired [Nonempty J] (k : ℕ) (r : I → ℕ) (b : J → ℕ) (A : J → Table H) (B : I → Table H)
    (safe : SpectralSafe k r b A B) : ∃ j, (A j).Paired := by
  by_contra! hp
  obtain ⟨z,unit,hneg⟩ := phase_negative A hp (fun _ => 1) (fun _ => zero_lt_one)
  have hz : IsShift (fun _ : Unit => z) := by
    intro t
    exact ⟨Equiv.refl _,fun _ a => by simp [unit]⟩
  have h := safe Unit (fun _ => z) 0 (by norm_num) hz (by simp [unit])
  norm_num [gap,E,D,moment] at h
  simp only [one_mul] at hneg
  exact hneg.not_ge h

theorem unique_spectral_iff (k : ℕ) (odd : Odd k) (r : I → ℕ) (b : Unit → ℕ)
    (hr : ∀ i, 1 ≤ r i) (hb : ∀ j, 1 ≤ b j) (tot : (∑ i, r i) + ∑ j, b j = k)
    (A : Unit → Table H) (B : I → Table H)
    (ha : ∀ j, size (A j).count = (k:ℝ) - b j)
    (ht : ∀ i, size (B i).count = (k:ℝ) - r i)
    (targetOdd : ∀ i, Odd (B i).len) (len : ∀ i, 3 ≤ size (B i).count) :
    SpectralSafe k r b A B ↔ (A ()).Paired ∧ ∀ i, Pass (translated A) (B i).count := by
  constructor
  · intro h
    obtain ⟨j,hj⟩ := some_paired k r b A B h
    exact ⟨hj,spectral_necessary k r b A B targetOdd hr len h⟩
  · rintro ⟨hp,h⟩
    exact (spectral_iff k odd r b hr hb tot A B ha ht targetOdd len (fun _ => hp)).mpr h

structure Twist (H : Type) where
  perm : Equiv.Perm H
  swap : H → Bool

def Twist.apply (t : Twist H) (B : Table H) : Table H :=
  ⟨fun a => if t.swap a then B.minus (t.perm a) else B.plus (t.perm a),
   fun a => if t.swap a then B.plus (t.perm a) else B.minus (t.perm a)⟩

omit [Group H] [Fintype H] in
lemma Twist.pair (t : Twist H) (B : Table H) (h : (t.apply B).Paired) : B.Paired := by
  intro a
  specialize h (t.perm.symm a)
  simp only [Twist.apply,Equiv.apply_symm_apply] at h
  split at h
  · exact h.symm
  exact h

variable {Y Ω X : Type} [Fintype Ω] [Fintype X] [Nonempty X] {k : ℕ}

omit [Group H] in
theorem phase_obstruction (L : Ω → Fin k → Y) (T : J → Table H) [Nonempty J]
    (tw : J × X → Twist H) (w : J × X → ℝ) (hw : ∀ i, 0 < w i)
    (realization : ∀ z : H → ℂ, (∀ a, ‖z a‖ = 1) → ∃ g, (∀ x, |g x| ≤ 1) ∧
      score L g = ∑ i, w i * (term ((tw i).apply (T i.1)) z).re)
    (com : Common L) : ∃ j, (T j).Paired := by
  by_contra! hn
  obtain ⟨z,hz,hneg⟩ := phase_negative (fun i => (tw i).apply (T i.1))
    (fun i h => hn _ ((tw i).pair _ h)) w hw
  obtain ⟨g,hg,he⟩ := realization z hz
  exact hneg.not_ge (he ▸ com g hg)
end F16
