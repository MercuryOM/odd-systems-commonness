import Moment
noncomputable section
namespace F16
open Finset
variable {S H X : Type*} [Fintype S] [Fintype H] [Fintype X]
variable {A : S → H → ℕ} {B : H → ℕ} {w : S → ℝ} {m P : ℝ}

theorem weightedBound (p : Fits A B w) (hm : 0 ≤ m) (h1 : m ≤ 1)
    (r : S → ℕ) (c : ℕ) (hc : (c:ℝ) ≤ ∑ s, w s * r s)
    (u : X → H → ℝ) (hu : ∀ x a, 0 ≤ u x a) (l2 : ∀ a, ∑ x, (u x a)^2 ≤ 1)
    (hs : ∀ s, E m (r s) * (∑ x, monoTerm (A s) (u x)) ≤ P) :
    E m c * (∑ x, monoTerm B (u x))^2 ≤ P := by
  let f := fun x => ∑ s, w s * (E m (r s) * monoTerm (A s) (u x))
  let g := fun x => ∏ a, u x a ^ slack A B w a
  have hf (x : X) : 0 ≤ f x := sum_nonneg fun s _ => mul_nonneg (p.nn s)
    (mul_nonneg (ep hm _).le (mono_nn _ (hu x)))
  have hg (x : X) : 0 ≤ g x := prod_nonneg fun a _ => Real.rpow_nonneg (hu x a) _
  have sf : ∑ x, f x ≤ P := by
    unfold f
    rw [sum_comm]
    calc
      _ ≤ ∑ s, w s * P := by
        apply sum_le_sum
        intro s _
        rw [← mul_sum, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (hs s) (p.nn s)
      _ = _ := by rw [← sum_mul,p.total,one_mul]
  have sg : ∑ x, g x ≤ 1 :=
    slackBound _ (fun a => sub_nonneg.mpr (p.cap a)) p.slack_sum u hu l2
  have hx (x : X) : E m c * monoTerm B (u x)^2 ≤ f x * g x := by
    rw [splitPower p _ (hu x), ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (hg x)
    apply (mul_le_mul_of_nonneg_right (coeffMean hm h1 w p.nn p.total r c hc)
      (prod_nonneg fun s _ => Real.rpow_nonneg (mono_nn (A s) (hu x)) (w s))).trans
    rw [← prod_mul_distrib]
    have hh (s : S) : E m (r s)^w s * (monoTerm (A s) (u x))^w s =
        (E m (r s) * monoTerm (A s) (u x))^w s := (Real.mul_rpow (ep hm (r s)).le (mono_nn (A s) (hu x))).symm
    simp_rw [hh]
    exact Real.geom_mean_le_arith_mean_weighted univ w _
      (fun s _ => p.nn s) p.total (fun s _ => mul_nonneg (ep hm _).le (mono_nn _ (hu x)))
  have cs := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (r := fun x => Real.sqrt (E m c) * monoTerm B (u x))
    (f := f) (g := g) (fun x _ => hf x) (fun x _ => hg x)
    (fun x _ => by rw [mul_pow,Real.sq_sqrt (ep hm _).le]; exact hx x)
  rw [← mul_sum, mul_pow,Real.sq_sqrt (ep hm _).le] at cs
  exact cs.trans ((mul_le_of_le_one_right (sum_nonneg fun x _ => hf x) sg).trans sf)

theorem targetCost (pass : Pass A B) (hm : 0 ≤ m) (h1 : m ≤ 1)
    {k r C : ℕ} (odd : Odd k) (hC : C ≤ k)
    (b : S → ℕ) (hb : ∀ s, 1 ≤ b s ∧ b s ≤ C)
    (hlen : ∀ s, size (A s) = (k:ℝ) - b s) (ht : size B = (k:ℝ) - r)
    (u : X → H → ℝ) (hu : ∀ x a, 0 ≤ u x a) (l2 : ∀ a, ∑ x, (u x a)^2 ≤ 1)
    (hs : ∀ s, E m (b s) * (∑ x, monoTerm (A s) (u x)) ≤ P)
    (T : ℝ) (hT : -T ≤ ∑ x, monoTerm B (u x)) :
    ((k:ℝ)-C) * (-(D m r * T)) ≤ r * ((E m k-1)+P) := by
  obtain ⟨w,p⟩ := pass
  let c := max 1 (2*r-k)
  let h := (k-c)/2
  have hmean : (c:ℝ) ≤ ∑ s, w s * b s := by
    have lo : (1:ℝ) ≤ ∑ s, w s * b s := by
      calc
        _ = ∑ s, w s * 1 := by simp [p.total]
        _ ≤ _ := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast (hb s).1) (p.nn s)
    have av := p.average k r b hlen ht
    by_cases hsmall : 2*r ≤ k+1
    · have : c = 1 := by omega
      simpa [this]
    have e : c+k = 2*r := by omega
    have ee : (c:ℝ)+k = 2*r := by exact_mod_cast e
    linarith
  have hc : c ≤ C := by
    have top : (∑ s, w s * b s) ≤ (C:ℝ) := by
      calc
        _ ≤ ∑ s, w s * C := sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
          (by exact_mod_cast (hb s).2) (p.nn s)
        _ = _ := by rw [← sum_mul,p.total,one_mul]
    exact_mod_cast hmean.trans top
  obtain ⟨z,hz⟩ := odd
  have eq : 2*h+c = k := by omega
  have br := budget hm h1 (show r ≤ h+c by omega)
  rw [eq] at br
  let U := ∑ x, monoTerm B (u x)
  have un : 0 ≤ U := sum_nonneg fun x _ => mono_nn _ (hu x)
  have bound : E m c * U^2 ≤ P := weightedBound p hm h1 b c hmean u hu l2 hs
  let R := E m k-1
  have rn : 0 ≤ R := sub_nonneg.mpr (bias hm _).1
  have dn := (bias hm r).2
  have key : (h * D m r * U)^2 ≤ (r:ℝ)^2 * (R * P) := by
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_right br (sq_nonneg U)).trans
    dsimp [R]
    linarith only [mul_le_mul_of_nonneg_left bound (mul_nonneg (sq_nonneg (r:ℝ)) rn)]
  have aux : 2 * (h * D m r * U) ≤ r * (R+P) := by
    have pn : 0 ≤ P := (mul_nonneg (ep hm _).le (sq_nonneg U)).trans bound
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [key,sq_nonneg ((r:ℝ) * (R-P))]
  have diff : (k:ℝ)-C ≤ 2*h := by
    have he : (2:ℝ)*h+c=k := by exact_mod_cast eq
    linarith [show (c:ℝ) ≤ C by exact_mod_cast hc]
  calc
    _ ≤ ((k:ℝ)-C) * (D m r * U) := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT dn)
        (sub_nonneg.mpr (by exact_mod_cast hC))
    _ ≤ (2*h) * (D m r * U) := mul_le_mul_of_nonneg_right diff (mul_nonneg dn un)
    _ = 2 * (h * D m r * U) := by ring
    _ ≤ _ := aux
end F16
