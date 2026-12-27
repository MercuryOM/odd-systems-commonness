import PhaseScore
noncomputable section
namespace Two
open Finset F16 Filter Topology
variable {p k : ℕ} [Fact p.Prime]

lemma leading {S : Type} [Fintype S] (n : S → ℕ) (a : S → ℝ) (l : ℕ)
    (low : ∀ s, l ≤ n s)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ ∑ s, t ^ n s * a s) :
    0 ≤ ∑ s : {s // n s = l}, a s.val := by
  let f := fun t : ℝ => ∑ s, t ^ (n s - l) * a s
  have ht : Continuous f := by unfold f; fun_prop
  have pos : 0 ≤ f 0 := by
    have ev : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), 0 ≤ f t := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with t ht0 ht1
      have hp : 0 < t := ht0
      apply nonneg_of_mul_nonneg_right _ (pow_pos hp l)
      unfold f
      rw [mul_sum]
      have he (i : S) : t^l * (t ^ (n i - l) * a i) = t ^ n i * a i := by
        rw [← mul_assoc,← pow_add,Nat.add_sub_of_le (low i)]
      simp_rw [he]
      exact h t hp (le_of_lt ht1)
    exact ge_of_tendsto (ht.continuousWithinAt (s:=Set.Ioi 0) (x:=0)) ev
  unfold f at pos
  rw [← Fintype.sum_subtype_add_sum_subtype (fun s => n s = l)] at pos
  have eq (s : {s // n s = l}) : n s.val - l = 0 := by rw [s.property,Nat.sub_self]
  have ne (s : {s // ¬ n s = l}) : n s.val - l ≠ 0 := by
    have := low s.val
    have := s.property
    omega
  simpa only [eq,pow_zero,one_mul,zero_pow (ne _),zero_mul,sum_const_zero,add_zero] using pos

theorem shortest_paired (M : Mat p k) (h : Admissible M) (hc : IsCommon M)
    (j₀ : J M) (low : ∀ j : J M, (A M j₀).len ≤ (A M j).len) :
    ∃ j : J M, (A M j).len = (A M j₀).len ∧ (A M j).Paired := by
  classical
  let l := (A M j₀).len
  let S := {j : J M // (A M j).len = l}
  let _ : Nonempty S := ⟨⟨j₀,rfl⟩⟩
  by_contra! hn
  let T := fun i : S × Ax p 1 => (twist i.2.2).apply (A M i.1.val)
  have hu (i : S × Ax p 1) : ¬ (T i).Paired :=
    fun ht => hn _ i.1.property ((twist i.2.2).pair _ ht)
  obtain ⟨z,hz,neg⟩ := phase_negative T hu
    (fun i => rad p ^ (A M i.1.val).len) (fun _ => pow_pos (rad_pos p) _)
  rw [Fintype.sum_prod_type] at neg
  have pos (t : ℝ) (ht : 0 < t) (h1 : t ≤ 1) :
      0 ≤ ∑ j, t ^ (A M j).len * coeffPhase M j z := by
    rw [← trial_score M h]
    exact (common_iff_random _).mpr (hc 1 (by decide)) _
      (trial_bound h.primeOdd z hz ht.le h1)
  exact neg.not_ge (leading (fun j => (A M j).len) (fun j => coeffPhase M j z) l low pos)

theorem unique_iff (M : Mat p k) (h : Admissible M) (one : Fintype.card (J M) = 1) :
    IsCommon M ↔ AllPaired M ∧ AllPass M := by
  constructor
  · intro hc
    have hs := Fintype.card_le_one_iff_subsingleton.mp one.le
    refine ⟨fun j => ?_,necessity M h hc⟩
    obtain ⟨i,_,hi⟩ := shortest_paired M h hc j
      (fun a => by rw [Subsingleton.elim a j])
    rwa [Subsingleton.elim j i]
  exact fun hp => sufficiency M h hp.1 hp.2
end Two
