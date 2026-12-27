import Count
import Mathlib.GroupTheory.QuotientGroup.Basic
noncomputable section
namespace Two
open Finset F16
variable {p d k : ℕ} [Fact p.Prime]

def pm (p : ℕ) : Subgroup (ZMod p)ˣ where
  carrier := {a | a = 1 ∨ a = -1}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro a b (rfl|rfl) (rfl|rfl) <;> simp
  inv_mem' := by
    rintro a (rfl|rfl) <;> simp

abbrev H (p : ℕ) := (ZMod p)ˣ ⧸ pm p
instance signFinite (p : ℕ) [Fact p.Prime] : Fintype (H p) := Fintype.ofFinite _
def cls (a : (ZMod p)ˣ) : H p := QuotientGroup.mk a
def rep (t : H p) : (ZMod p)ˣ := Classical.choose (QuotientGroup.mk_surjective t)

lemma rep_cls (t : H p) : cls (rep t) = t := Classical.choose_spec (QuotientGroup.mk_surjective t)

lemma sign_eq {a b : (ZMod p)ˣ} : cls a = cls b ↔ a = b ∨ a = -b := by
  rw [cls,cls,QuotientGroup.eq_iff_div_mem]
  change a/b = 1 ∨ a/b = -1 ↔ _
  simp [div_eq_iff_eq_mul]

lemma sign_prod (s t : H p) : rep (s*t) = rep s * rep t ∨ rep (s*t) = -(rep s * rep t) := by
  apply sign_eq.mp
  rw [rep_cls,show cls (rep s * rep t) = cls (rep s) * cls (rep t) from rfl,rep_cls,rep_cls]

def val (t : H p) : ZMod p := rep t
lemma val_ne (t : H p) : val t ≠ 0 := (rep t).ne_zero

def signed (x : H p × Bool) : (ZMod p)ˣ := if x.2 then -rep x.1 else rep x.1
lemma cls_signed (x : H p × Bool) : cls (signed x) = x.1 := by
  exact (sign_eq.mpr (show signed x = rep x.1 ∨ signed x = -rep x.1 by
    unfold signed; split <;> simp)).trans (rep_cls _)

lemma signed_bij (hp : 2 < p) : Function.Bijective (signed (p := p)) := by
  have hne (a : H p) : val a ≠ -val a := by
    intro h
    have ht : (2:ZMod p) ≠ 0 := by
      have h2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by decide) hp
      simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h2
    apply (mul_ne_zero ht (val_ne a))
    rw [two_mul]
    exact eq_neg_iff_add_eq_zero.mp h
  constructor
  · rintro ⟨s,b⟩ ⟨t,c⟩ he
    have e : s = t := (cls_signed (s,b)).symm.trans ((congrArg cls he).trans (cls_signed _))
    subst t
    have hn : rep s ≠ -rep s := fun h => hne s (congrArg Units.val h)
    cases b <;> cases c <;> simp_all [signed]
  · intro u
    rcases sign_eq.mp (rep_cls (cls u)) with h|h
    · exact ⟨(cls u,false),h⟩
    exact ⟨(cls u,true),by simp [signed,h]⟩

def code (x : Option (H p × Bool)) : ZMod p :=
  Option.elim x 0 (fun y => (signed y : ZMod p))

lemma code_bij (hp : 2 < p) : Function.Bijective (code (p := p)) := by
  constructor
  · rintro (_|a) (_|b) h
    · rfl
    · exact False.elim ((signed b).ne_zero h.symm)
    · exact False.elim ((signed a).ne_zero h)
    exact congrArg some ((signed_bij hp).1 (Units.ext h))
  · intro a
    by_cases h : a = 0
    · exact ⟨none,h.symm⟩
    obtain ⟨x,hx⟩ := (signed_bij hp).2 (Units.mk0 a h)
    exact ⟨some x,congrArg Units.val hx⟩
end Two
