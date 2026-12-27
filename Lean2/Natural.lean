import Support
noncomputable section
namespace Two
open Finset F16
variable {p k : ℕ} [Fact p.Prime]

def Nonredundant (M : Mat p k) := ∀ i j : Fin k, i ≠ j → ∀ s t : ZMod p,
  ¬ ∀ l, M.a l * s + M.b l * t =
    (if l = i then 1 else 0) - (if l = j then 1 else 0)

structure Admissible (M : Mat p k) : Prop where
  primeOdd : 2 < p
  big : 5 ≤ k
  odd : Odd k
  rank : M.rank
  nz : M.nz
  nr : Nonredundant M

def IsCommon (M : Mat p k) := ∀ d, 0 < d → RandomBound (enum M d)
def AllPass (M : Mat p k) := ∀ i : I M, Pass (translated (A M)) (B M i).count
def AllPaired (M : Mat p k) := ∀ j : J M, (A M j).Paired

lemma size_as_len (M : Mat p k) (t : Dir M) : size (tab M t).count = ((tab M t).len:ℝ) := by
  simp [size,Table.len]

theorem necessity (M : Mat p k) (h : Admissible M) (com : IsCommon M) : AllPass M := by
  have ns : ∀ t, (tab M t).len ≠ 1 :=
    fun t e => singleton_bad h.primeOdd M h.rank h.big t e (com 2 (by decide))
  have uni := uniform M h.rank (no_single h.primeOdd M h.rank h.nz h.big ns)
  intro i
  by_contra fail
  have len : 3 ≤ size (B M i).count := by
    rw [B,size_as_len]
    have hi := ns i.val
    obtain ⟨z,hz⟩ := oddB h.primeOdd M h.odd i
    unfold B at hz
    exact_mod_cast (show 3 ≤ (tab M i.val).len by omega)
  obtain ⟨d,hd,neg⟩ := model_failure (enum M) (ri M) (bj M) (A M) (B M) h.odd
    (evenA h.primeOdd M h.odd) (oddB h.primeOdd M h.odd) (fun d _ => uni d)
    (sparse_model h.primeOdd M h.rank h.nz) i (r_pos M h.nz _) len fail
  exact neg (com d hd)

theorem sufficiency (M : Mat p k) (h : Admissible M) (pair : AllPaired M) (pass : AllPass M) :
    IsCommon M := by
  apply (all_random (enum M)).mpr
  apply sufficient_of_expansion (enum M) (ri M) (bj M) (A M) (B M)
    (expand_full (enum M) (ri M) (bj M) (A M) (B M) h.odd
      (evenA h.primeOdd M h.odd) (oddB h.primeOdd M h.odd)
      (full_model h.primeOdd M h.rank h.nz))
  intro X inst z m hm shift energy
  exact spectral_sufficient k h.odd (ri M) (bj M)
    (fun i => r_pos M h.nz i.val) (fun j => r_pos M h.nz j.val) (total_r M h.nz)
    (A M) (B M) (fun j => size_tab h.primeOdd M j.val) (fun i => size_tab h.primeOdd M i.val)
    pair pass z shift (fun a => (le_add_of_nonneg_left (sq_nonneg m)).trans (energy a)) hm

theorem paired_iff (M : Mat p k) (h : Admissible M) (pair : AllPaired M) :
    IsCommon M ↔ AllPass M := ⟨necessity M h,sufficiency M h pair⟩

theorem failure (M : Mat p k) (h : Admissible M) (i : I M)
    (fail : ¬ Pass (translated (A M)) (B M i).count) :
    ∃ d, 0 < d ∧ ∃ f : V p d → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      density (enum M d) f + density (enum M d) (fun x => 1 - f x) < 2/2^k := by
  have neg : ¬ IsCommon M := fun hc => fail (necessity M h hc i)
  unfold IsCommon RandomBound at neg
  push Not at neg
  exact neg
end Two
