module

public import PaperLib.Combinatorics.MatroidHodge.LorentzianPolynomial
public import TauCeti.RingTheory.MvPolynomial.Rescale

import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import TauCeti.LinearAlgebra.QuadraticForm.Signature
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# M-Convexity, Lorentzian Polynomials, Normalization, and Variable Operations
Develops M-convex sets (`IsMConvex`), full Brändén–Huh Lorentzian polynomials
(`MvPolynomial.IsLorentzian`), factorial normalization (`MvPolynomial.normalizePoly`), and
Lorentzianity-preserving variable operations (`rename`, `rescale`, `killCompl`, `blowUpVars`),
proving Lorentzianity of `Matroid.basisGenPoly` for all finite matroids of arbitrary rank.

## Main declarations
- `IsMConvex`, `isMConvex_{empty,singleton,degree_eq,degree_le_one}`, `IsMConvex.{degree_eq,
  image_mapDomain,congr,comap_mapDomain,inter_supp_subset,pderiv,iterPDeriv}`,
  `Matroid.isMConvex_support_basisGenPoly`.
- `MvPolynomial.IsLorentzian`, `MvPolynomial.isLorentzian_{zero,C_of_nonneg,X}`,
  `MvPolynomial.IsLorentzian.{smul_of_nonneg,pderiv,iterPDeriv}`,
  `MvPolynomial.isLorentzian_{zero,one,two,succ_succ_succ,of_two_lt}_iff`,
  `Matroid.isLorentzian_basisGenPoly`.
- `MvPolynomial.normalizePoly`, `MvPolynomial.{coeff,support}_normalizePoly`,
  `MvPolynomial.IsHomogeneous.normalizePoly`, `MvPolynomial.normalizePoly_coeff_nonneg`,
  `MvPolynomial.normalizePoly_eq_self_of_squarefree`, `Matroid.normalizePoly_basisGenPoly`.
- `PaperLib.MvPolynomial.pderiv_rescale`, `MvPolynomial.blowUpVars`,
  `MvPolynomial.IsLorentzian.{rename_injective,rename_equiv,rescale,killCompl,blowUpVars}`.
- `isMConvex_finTwo_quad_full`, `not_isMConvex_finTwo_quad_pure`,
  `MvPolynomial.{not_isLorentzian_of_not_isMConvex,isLorentzian_X_mul_X_finTwo}`,
  `MvPolynomial.{isMConvex_support_bivarHomogenize_iff,isLorentzian_bivarHomogenize_iff}`,
  `MvPolynomial.isUltraLogConcaveFin_of_isLorentzian_bivarHomogenize`,
  `MvPolynomial.not_isLorentzian_bivarHomogenize_of_not_isUltraLogConcaveFin`,
  `MvPolynomial.not_isLorentzian_completeHomog_finTwo`.
-/

@[expose] public section

open Finset MvPolynomial

/-! ### 1. M-Convexity of Multi-Index Sets and Polynomial Supports -/

section MConvex
variable {I W : Type*}

private lemma finsupp_unit_induction {α : Type*} {P : (α →₀ ℕ) → Prop} (h0 : P 0)
    (hstep : ∀ (m : α →₀ ℕ) (a : α), P m → P (m + Finsupp.single a 1)) (m : α →₀ ℕ) : P m := by
  suffices h : ∀ γ m : α →₀ ℕ, P m → P (m + γ) by simpa using h m 0 h0
  intro γ; induction γ using Finsupp.induction_linear with
  | zero => intro _ hm; simpa using hm
  | add _ _ ih₁ ih₂ => intro m hm; rw [← add_assoc]; exact ih₂ _ (ih₁ m hm)
  | single a n =>
    induction n with
    | zero => intro _ hm; simpa using hm
    | succ _ ihn => intro m hm; rw [Finsupp.single_add, ← add_assoc]; exact hstep _ a (ihn m hm)

private lemma iterPDeriv_add_single {R : Type*} [CommSemiring R] (α : I →₀ ℕ) (i : I)
    (f : MvPolynomial I R) :
    MvPolynomial.iterPDeriv (α + Finsupp.single i 1) f =
      MvPolynomial.pderiv i (MvPolynomial.iterPDeriv α f) := by
  rw [add_comm, iterPDeriv_add, mul_apply_eq_comp, iterPDeriv_single, pow_one]; rfl

/-- A set $S \subseteq (I \to_0 \mathbb{N})$ is $\mathrm{M}$-convex if for all $a, b \in S$ and
$i \in I$ with $b_i < a_i$, there exists $j \in I$ with $a_j < b_j$ and $a - e_i + e_j \in S$. -/
def IsMConvex (S : Set (I →₀ ℕ)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ i : I, b i < a i →
    ∃ j : I, a j < b j ∧ a - Finsupp.single i 1 + Finsupp.single j 1 ∈ S

lemma isMConvex_def (S : Set (I →₀ ℕ)) :
    IsMConvex S = (∀ a ∈ S, ∀ b ∈ S, ∀ i : I, b i < a i →
      ∃ j : I, a j < b j ∧ a - Finsupp.single i 1 + Finsupp.single j 1 ∈ S) := rfl

lemma isMConvex_iff {S : Set (I →₀ ℕ)} :
    IsMConvex S ↔ ∀ a ∈ S, ∀ b ∈ S, ∀ i : I, b i < a i →
      ∃ j : I, a j < b j ∧ a - Finsupp.single i 1 + Finsupp.single j 1 ∈ S := Iff.rfl

@[simp] theorem isMConvex_empty : IsMConvex (∅ : Set (I →₀ ℕ)) := fun _ ha ↦ False.elim ha

@[simp] theorem isMConvex_singleton (a : I →₀ ℕ) : IsMConvex ({a} : Set (I →₀ ℕ)) := by
  rintro _ rfl _ rfl i hi; exact False.elim (lt_irrefl _ hi)

private lemma degree_tsub_single_add_single {a : I →₀ ℕ} {i j : I} (hi : 1 ≤ a i) :
    (a - Finsupp.single i 1 + Finsupp.single j 1).degree = a.degree := by
  have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
  rw [map_add, Finsupp.degree_single] at h ⊢; exact h

/-- The discrete simplex $\{a : I \to_0 \mathbb{N} \mid \deg(a) = n\}$ is $\mathrm{M}$-convex. -/
theorem isMConvex_degree_eq (n : ℕ) : IsMConvex {a : I →₀ ℕ | a.degree = n} := by
  classical
  intro a ha b hb i hbi; change a.degree = n at ha; change b.degree = n at hb
  have hex : ∃ j : I, a j < b j := by
    by_contra hle; push Not at hle; let T : Finset I := a.support ∪ b.support
    have hs : ∀ c : I →₀ ℕ, c.support ⊆ T → c.degree = ∑ v ∈ T, c v := fun c hc ↦
      (Finsupp.degree_apply c).trans <|
        Finset.sum_subset hc fun _ _ hv ↦ Finsupp.notMem_support_iff.mp hv
    have hlt : b.degree < a.degree := (hs b Finset.subset_union_right).symm ▸
      (hs a Finset.subset_union_left).symm ▸ Finset.sum_lt_sum (fun v _ ↦ hle v)
        ⟨i, Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr (by omega)), hbi⟩
    omega
  obtain ⟨j, hj⟩ := hex; exact ⟨j, hj, (degree_tsub_single_add_single (by omega)).trans ha⟩

/-- Every set of multi-indices of constant degree $d \le 1$ is $\mathrm{M}$-convex. -/
theorem isMConvex_degree_le_one {S : Set (I →₀ ℕ)} {d : ℕ} (hd : d ≤ 1)
    (hdeg : ∀ a ∈ S, a.degree = d) : IsMConvex S := by
  classical
  have eq1 : ∀ {a : I →₀ ℕ} {i : I}, a.degree ≤ 1 → 1 ≤ a i → a = Finsupp.single i 1 := by
    intro a i _ hi; have hge := Finsupp.single_le_iff.mpr hi
    have h := congr_arg Finsupp.degree (tsub_add_cancel_of_le hge)
    rw [map_add, Finsupp.degree_single] at h
    exact (tsub_add_cancel_of_le hge).symm.trans
      (by rw [(Finsupp.degree_eq_zero_iff (a - Finsupp.single i 1)).mp (by omega), zero_add])
  intro a ha b hb i hbi; have hda := hdeg a ha; have hdb := hdeg b hb
  have ha_eq := eq1 (a := a) (i := i) (by omega) (by omega)
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr (show b ≠ 0 from fun h0 ↦ by
    rw [h0, map_zero] at hdb; rw [ha_eq, Finsupp.degree_single] at hda; omega)
  have hb_eq :=
    eq1 (a := b) (i := j) (by omega) (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  have hij : i ≠ j := by rintro rfl; rw [ha_eq, hb_eq] at hbi; omega
  exact ⟨j, by rw [ha_eq, hb_eq, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hij.symm]; omega,
    by rwa [ha_eq, tsub_self, zero_add, ← hb_eq]⟩

/-- All multi-indices in an $\mathrm{M}$-convex set have the same total degree. -/
theorem IsMConvex.degree_eq {S : Set (I →₀ ℕ)} (hS : IsMConvex S)
    {a b : I →₀ ℕ} (ha : a ∈ S) (hb : b ∈ S) : a.degree = b.degree := by
  classical
  have hle : ∀ {x y : I →₀ ℕ}, x ∈ S → y ∈ S → x.degree ≤ y.degree := fun {x y} hx hy ↦ by
    suffices h : ∀ n : ℕ, ∀ z ∈ S, (z - y).degree = n → z.degree ≤ y.degree from
      h (x - y).degree x hx rfl
    intro n; induction n with
    | zero =>
      intro z _ hz0
      have hzy : z ≤ y := tsub_eq_zero_iff_le.mp ((Finsupp.degree_eq_zero_iff (z - y)).mp hz0)
      rw [Finsupp.degree_apply, Finsupp.degree_apply]
      exact (Finset.sum_le_sum fun v _ ↦ hzy v).trans (Finset.sum_le_sum_of_subset fun v hv ↦ by
        rw [Finsupp.mem_support_iff] at hv ⊢; have := hzy v; omega)
    | succ n ih =>
      intro z hz hdeg
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr
        (show z - y ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdeg; omega)
      have hyi : y i < z i := by rw [Finsupp.mem_support_iff, Finsupp.tsub_apply] at hi; omega
      obtain ⟨j, hjlt, hz'⟩ := hS z hz y hy i hyi; have hij : i ≠ j := fun h ↦ by subst h; omega
      have hsub : (z - Finsupp.single i 1 + Finsupp.single j 1) - y =
          (z - y) - Finsupp.single i 1 := by
        ext v; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
        by_cases hvi : v = i
        · subst hvi; simp only [↓reduceIte, hij]; omega
        · by_cases hvj : v = j
          · subst hvj; simp only [hvi, ↓reduceIte]; omega
          · simp [hvi, hvj]
      have h1 := congr_arg Finsupp.degree (tsub_add_cancel_of_le (show Finsupp.single i 1 ≤ z - y
        by rw [Finsupp.single_le_iff, Finsupp.tsub_apply]; omega))
      rw [map_add, Finsupp.degree_single, hdeg, ← hsub] at h1
      rw [← degree_tsub_single_add_single (a := z) (i := i) (j := j) (by omega)]
      exact ih _ hz' (by omega)
  exact le_antisymm (hle ha hb) (hle hb ha)

private lemma mapDomain_tsub_single {a : I →₀ ℕ} {i : I} (hi : 1 ≤ a i) (f : I → W) :
    (a - Finsupp.single i 1).mapDomain f = a.mapDomain f - Finsupp.single (f i) 1 := by
  have h := congr_arg (Finsupp.mapDomain f) (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hi))
  rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single] at h; rw [← h, add_tsub_cancel_right]

/-- Injective pushforward via `Finsupp.mapDomain` preserves $\mathrm{M}$-convexity. -/
theorem IsMConvex.image_mapDomain {f : I → W} (hf : Function.Injective f)
    {S : Set (I →₀ ℕ)} (hS : IsMConvex S) : IsMConvex (Finsupp.mapDomain f '' S) := by
  classical
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
    (Finsupp.mem_support_iff.mpr (Nat.zero_le _ |>.trans_lt hw).ne'))
  rw [Finsupp.mapDomain_apply_of_injective hf, Finsupp.mapDomain_apply_of_injective hf] at hw
  obtain ⟨j, hjlt, hjmem⟩ := hS a ha b hb i hw
  refine ⟨f j, by simpa [Finsupp.mapDomain_apply_of_injective hf] using hjlt,
    a - Finsupp.single i 1 + Finsupp.single j 1, hjmem, ?_⟩
  rw [Finsupp.mapDomain_add, mapDomain_tsub_single (by omega) f, Finsupp.mapDomain_single]

/-- Transporting an $\mathrm{M}$-convex set along `e : I ≃ W` preserves $\mathrm{M}$-convexity. -/
theorem IsMConvex.congr (e : I ≃ W) {S : Set (I →₀ ℕ)} (hS : IsMConvex S) :
    IsMConvex (Finsupp.equivCongrLeft e '' S) := by
  have heq : Finsupp.equivCongrLeft e '' S = Finsupp.mapDomain e '' S := by
    ext m
    simp only [Set.mem_image, Finsupp.equivCongrLeft_apply, Finsupp.equivMapDomain_eq_mapDomain]
  rw [heq]; exact hS.image_mapDomain e.injective

theorem isMConvex_congr_iff (e : I ≃ W) {S : Set (I →₀ ℕ)} :
    IsMConvex (Finsupp.equivCongrLeft e '' S) ↔ IsMConvex S :=
  ⟨fun h ↦ by simpa [← Finsupp.equivCongrLeft_symm] using h.congr e.symm, fun h ↦ h.congr e⟩

/-- Pulling back an $\mathrm{M}$-convex set along `Finsupp.mapDomain π` for any $\pi : W \to I$. -/
theorem IsMConvex.comap_mapDomain {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (π : W → I) :
    IsMConvex {a : W →₀ ℕ | a.mapDomain π ∈ S} := by
  classical
  have happly : ∀ (γ : W →₀ ℕ) (v : I) (T : Finset W), γ.support ⊆ T →
      (γ.mapDomain π) v = ∑ w ∈ T.filter (fun w : W ↦ π w = v), γ w := fun γ v T hT ↦ by
    rw [Finsupp.mapDomain, Finsupp.sum_of_support_subset γ hT _ (fun _ _ ↦ Finsupp.single_zero _),
      sum_apply, Finset.sum_filter]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Finsupp.single_apply, eq_comm]
  intro a ha b hb w₁ hw₁
  by_cases hfib : ∃ w₂ : W, π w₂ = π w₁ ∧ a w₂ < b w₂
  · rcases hfib with ⟨w₂, hw₂_eq, hw₂_lt⟩; refine ⟨w₂, hw₂_lt, ?_⟩
    change (a - Finsupp.single w₁ 1 + Finsupp.single w₂ 1).mapDomain π ∈ S
    rw [Finsupp.mapDomain_add, mapDomain_tsub_single (by omega) π, Finsupp.mapDomain_single,
      hw₂_eq, tsub_add_cancel_of_le]
    · exact ha
    · rw [Finsupp.single_le_iff, happly a (π w₁) (a.support ∪ {w₁}) Finset.subset_union_left]
      exact (by omega : 1 ≤ a w₁).trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (by simp))
  · push Not at hfib; let T : Finset W := a.support ∪ b.support ∪ {w₁}
    have haT : a.support ⊆ T := Finset.subset_union_left.trans Finset.subset_union_left
    have hbT : b.support ⊆ T := Finset.subset_union_right.trans Finset.subset_union_left
    have hlt : (b.mapDomain π) (π w₁) < (a.mapDomain π) (π w₁) := by
      rw [happly b (π w₁) T hbT, happly a (π w₁) T haT]
      exact Finset.sum_lt_sum (fun w hw ↦ hfib w (Finset.mem_filter.mp hw).2)
        ⟨w₁, Finset.mem_filter.mpr ⟨by simp [T], rfl⟩, hw₁⟩
    obtain ⟨v₂, hv₂_lt, hv₂_mem⟩ := hS _ ha _ hb (π w₁) hlt
    rw [happly a v₂ T haT, happly b v₂ T hbT] at hv₂_lt
    obtain ⟨w₂, hw₂_mem, hw₂_lt⟩ := Finset.exists_lt_of_sum_lt hv₂_lt
    refine ⟨w₂, hw₂_lt, ?_⟩
    change (a - Finsupp.single w₁ 1 + Finsupp.single w₂ 1).mapDomain π ∈ S
    rw [Finsupp.mapDomain_add, mapDomain_tsub_single (by omega) π, Finsupp.mapDomain_single,
      (Finset.mem_filter.mp hw₂_mem).2]; exact hv₂_mem

/-- Restricting an $\mathrm{M}$-convex set to multi-indices supported in $p \subseteq I$. -/
theorem IsMConvex.inter_supp_subset {S : Set (I →₀ ℕ)} (hS : IsMConvex S) (p : Set I) :
    IsMConvex {a ∈ S | ∀ i : I, a i ≠ 0 → i ∈ p} := by
  classical
  rintro a ⟨haS, hap⟩ b ⟨hbS, hbp⟩ i hi
  obtain ⟨j, hjlt, hjS⟩ := hS a haS b hbS i hi; refine ⟨j, hjlt, hjS, fun v hv ↦ ?_⟩
  by_cases hvj : v = j
  · subst hvj; exact hbp v (by omega)
  · exact hap v fun hav ↦ hv (by simp [Ne.symm hvj, hav])

/-- Partial differentiation preserves $\mathrm{M}$-convexity of polynomial supports in char $0$. -/
theorem IsMConvex.pderiv {R : Type*} [CommSemiring R] [CharZero R] [NoZeroDivisors R]
    {f : MvPolynomial I R} (hf : IsMConvex (f.support : Set (I →₀ ℕ))) (i : I) :
    IsMConvex ((MvPolynomial.pderiv i f).support : Set (I →₀ ℕ)) := by
  classical
  have hs : ∀ m, m ∈ (MvPolynomial.pderiv i f).support ↔ m + Finsupp.single i 1 ∈ f.support :=
    fun m ↦ by
      rw [mem_support_iff, mem_support_iff, coeff_pderiv, mul_ne_zero_iff]
      exact and_iff_left (by rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
  intro a ha b hb k hbk
  obtain ⟨j, hjlt, hjmem⟩ := hf _ ((hs a).mp (Finset.mem_coe.mp ha)) _
    ((hs b).mp (Finset.mem_coe.mp hb)) k (by simp only [add_apply]; omega)
  refine ⟨j, by simp only [add_apply] at hjlt; omega, Finset.mem_coe.mpr ((hs _).mpr ?_)⟩
  convert Finset.mem_coe.mp hjmem using 1; ext v
  simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
  by_cases hkv : v = k <;> [subst hkv; skip] <;> simp only [↓reduceIte, *] <;> omega

/-- Iterated partial differentiation preserves $\mathrm{M}$-convexity of supports in char $0$. -/
theorem IsMConvex.iterPDeriv {R : Type*} [CommSemiring R] [CharZero R] [NoZeroDivisors R]
    {f : MvPolynomial I R} (hf : IsMConvex (f.support : Set (I →₀ ℕ))) (α : I →₀ ℕ) :
    IsMConvex ((MvPolynomial.iterPDeriv α f).support : Set (I →₀ ℕ)) := by
  induction α using finsupp_unit_induction with
  | h0 => simpa using hf | hstep _ i ih => rw [iterPDeriv_add_single]; exact ih.pderiv i
end MConvex

/-! ### 2. Matroid Basis Support M-Convexity -/

namespace Matroid
section BasisSupport
variable {I R : Type*} [CommSemiring R]

/-- $[x^m]\, g_M = 1$ iff $m$ is the $0$-$1$ indicator vector of a base of $M$, and $0$
otherwise. -/
theorem coeff_basisGenPoly_eq (M : Matroid I) [M.Finite] (m : I →₀ ℕ) :
    (M.basisGenPoly R).coeff m =
      @ite R (M.IsBase (m.support : Set I) ∧ ∀ i, m i ≤ 1) (Classical.propDecidable _) 1 0 := by
  classical
  have sum_eq : ∀ s : Finset I, (∑ e ∈ s, Finsupp.single e (1 : ℕ)) = m ↔
      (s : Set I) = (m.support : Set I) ∧ ∀ i, m i ≤ 1 := fun s ↦ by
    have happ : ∀ i : I, (∑ e ∈ s, Finsupp.single e (1 : ℕ)) i = if i ∈ s then 1 else 0 := by
      intro i; rw [sum_apply]; simp [Finsupp.single_apply]
    refine ⟨by rintro rfl; exact ⟨Set.ext fun i ↦ by simp [happ, Finsupp.mem_support_iff],
        fun i ↦ by rw [happ]; split_ifs <;> omega⟩,
      fun ⟨hset, hle⟩ ↦ Finsupp.ext fun i ↦ by
        rw [happ]; have hm := Set.ext_iff.mp hset i
        simp only [Finset.mem_coe, Finsupp.mem_support_iff] at hm
        by_cases hi : i ∈ s <;> simp only [hi, ↓reduceIte]
        · have := hm.mp hi; have := hle i; omega
        · have := mt hm.mpr hi; omega⟩
  have prodX : ∀ s : Finset I,
      (∏ e ∈ s, (X e : MvPolynomial I R)) =
        monomial (∑ e ∈ s, Finsupp.single e 1) (1 : R) := fun s ↦ by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons _ _ _ ih => rw [Finset.prod_cons, Finset.sum_cons, ih, X, monomial_mul_monomial, mul_one]
  have hs : {B : Set I | M.IsBase B}.Finite :=
    M.ground_finite.finite_subsets.subset fun _ hB ↦ IsBase.subset_ground hB
  have := hs.to_subtype; let _ := Fintype.ofFinite {B : Set I // M.IsBase B}
  rw [basisGenPoly_def, finsum_eq_sum_of_fintype, coeff_sum]
  simp_rw [show ∀ B : {B : Set I // M.IsBase B},
      (∏ᶠ e ∈ (B : Set I), (X e : MvPolynomial I R)).coeff m =
        if (B.val = (m.support : Set I) ∧ ∀ i, m i ≤ 1) then (1 : R) else 0 from fun B ↦ by
    rw [finprod_mem_eq_finite_toFinset_prod _ B.property.finite, prodX, coeff_monomial]
    congr 1; rw [eq_comm (a := m), sum_eq, Set.Finite.coe_toFinset]]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨(m.support : Set I), h.1⟩
      (fun _ _ hne ↦ ite_eq_right_iff.mpr fun ⟨hB, _⟩ ↦ absurd (Subtype.ext hB) hne)
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)]
    exact ite_eq_left_iff.mpr fun hc ↦ absurd ⟨rfl, h.2⟩ hc
  · exact Finset.sum_eq_zero fun B _ ↦
      ite_eq_right_iff.mpr fun ⟨hB, hle⟩ ↦ absurd ⟨hB ▸ B.property, hle⟩ h

/-- Every coefficient of $g_M$ over an ordered semiring with $0 \le 1$ is nonnegative. -/
theorem coeff_basisGenPoly_nonneg {S : Type*} [CommSemiring S] [PartialOrder S] [ZeroLEOneClass S]
    (M : Matroid I) [M.Finite] (m : I →₀ ℕ) : 0 ≤ (M.basisGenPoly S).coeff m := by
  rw [coeff_basisGenPoly_eq]; split_ifs <;> [exact zero_le_one; exact le_rfl]

theorem mem_support_basisGenPoly_iff [Nontrivial R] (M : Matroid I) [M.Finite] (m : I →₀ ℕ) :
    m ∈ (M.basisGenPoly R).support ↔ M.IsBase (m.support : Set I) ∧ ∀ i, m i ≤ 1 := by
  rw [mem_support_iff, coeff_basisGenPoly_eq]; split_ifs with h <;> simp [h]

/-- **Matroid Base-Exchange M-Convexity**: the support of $g_M$ is $\mathrm{M}$-convex. -/
theorem isMConvex_support_basisGenPoly [Nontrivial R] (M : Matroid I) [M.Finite] :
    IsMConvex ((M.basisGenPoly R).support : Set (I →₀ ℕ)) := by
  classical
  intro a ha b hb i hbi
  obtain ⟨haB, hale⟩ := (mem_support_basisGenPoly_iff (R := R) M a).mp ha
  obtain ⟨hbB, hble⟩ := (mem_support_basisGenPoly_iff (R := R) M b).mp hb
  have hai1 : a i = 1 := by have := hale i; omega
  have hi_mem : i ∈ ((a.support : Set I) \ (b.support : Set I)) :=
    ⟨Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega)),
      fun h ↦ by have := Finsupp.mem_support_iff.mp (Finset.mem_coe.mp h); omega⟩
  obtain ⟨j, ⟨hj_b, hj_a⟩, hB'⟩ := haB.exchange hbB hi_mem
  have haj0 : a j = 0 := by simpa [Finsupp.mem_support_iff] using hj_a
  have hbj1 : b j = 1 := by
    have := hble j; have : b j ≠ 0 := by simpa [Finsupp.mem_support_iff] using hj_b
    omega
  have hij : i ≠ j := by rintro rfl; omega
  refine ⟨j, by omega, (mem_support_basisGenPoly_iff (R := R) M _).mpr ⟨?_, fun k ↦ ?_⟩⟩
  · convert hB' using 1; ext k
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, add_apply, Finsupp.tsub_apply,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    by_cases hkj : k = j
    · subst hkj; simp [hij]
    · by_cases hki : k = i
      · subst hki; simp [hai1, hkj]
      · simp [hkj, hki]
  · simp only [add_apply, Finsupp.tsub_apply]; have := hale k
    by_cases hkj : j = k
    · subst hkj; simp [hij, haj0]
    · by_cases hki : i = k
      · subst hki; simp [hkj, hai1]
      · simp [hkj, hki, this]
end BasisSupport
end Matroid

/-! ### 3. Full Brändén–Huh Lorentzian Polynomials -/

namespace MvPolynomial

/-- A degree-$d$ polynomial $f \in K[x_i : i \in I]$ over a linearly ordered field is *Lorentzian*
if it has Lorentzian quadratic derivatives of degree $d$ and $\mathrm{M}$-convex support. -/
def IsLorentzian {I K : Type*} [Field K] [LinearOrder K] [Fintype I] (d : ℕ)
    (f : MvPolynomial I K) : Prop :=
  f.HasLorentzianQuadDerivs d ∧ IsMConvex (f.support : Set (I →₀ ℕ))

lemma isLorentzian_def {I K : Type*} [Field K] [LinearOrder K] [Fintype I] (d : ℕ)
    (f : MvPolynomial I K) :
    f.IsLorentzian d = (f.HasLorentzianQuadDerivs d ∧ IsMConvex (f.support : Set (I →₀ ℕ))) := rfl

@[simp, grind =] lemma isLorentzian_iff {I K : Type*} [Field K] [LinearOrder K] [Fintype I]
    {d : ℕ} {f : MvPolynomial I K} :
    f.IsLorentzian d ↔ f.HasLorentzianQuadDerivs d ∧ IsMConvex (f.support : Set (I →₀ ℕ)) := Iff.rfl

section LorentzianBasic
variable {I K : Type*} [Field K] [LinearOrder K] [Fintype I]
theorem IsLorentzian.hasLorentzianQuadDerivs {d : ℕ} {f : MvPolynomial I K}
    (hf : f.IsLorentzian d) : f.HasLorentzianQuadDerivs d := hf.1

theorem IsLorentzian.isHomogeneous {d : ℕ} {f : MvPolynomial I K}
    (hf : f.IsLorentzian d) : f.IsHomogeneous d := hf.1.1

theorem IsLorentzian.coeff_nonneg {d : ℕ} {f : MvPolynomial I K}
    (hf : f.IsLorentzian d) (m : I →₀ ℕ) : 0 ≤ f.coeff m := hf.1.2.1 m

theorem IsLorentzian.isMConvex_support {d : ℕ} {f : MvPolynomial I K}
    (hf : f.IsLorentzian d) : IsMConvex (f.support : Set (I →₀ ℕ)) := hf.2

private lemma isLorentzian_of_le_one {d : ℕ} (hd : d ≤ 1) {f : MvPolynomial I K} :
    f.IsLorentzian d ↔ f.IsHomogeneous d ∧ ∀ m : I →₀ ℕ, 0 ≤ f.coeff m :=
  ⟨fun hf ↦ ⟨hf.isHomogeneous, hf.coeff_nonneg⟩, fun ⟨hh, hnn⟩ ↦
    ⟨⟨hh, hnn, fun _ hα ↦ by omega⟩, isMConvex_degree_le_one hd fun _ ha ↦
      by rw [Finsupp.degree_apply]; exact (hh.degree_eq_sum_deg_support ha).symm⟩⟩

/-- Degree-$0$ Lorentzian polynomials are nonnegative constants. -/
theorem isLorentzian_zero_iff {f : MvPolynomial I K} :
    f.IsLorentzian 0 ↔ f.IsHomogeneous 0 ∧ ∀ m : I →₀ ℕ, 0 ≤ f.coeff m :=
  isLorentzian_of_le_one (by omega)

/-- Degree-$1$ Lorentzian polynomials are linear forms with nonnegative coefficients. -/
theorem isLorentzian_one_iff {f : MvPolynomial I K} :
    f.IsLorentzian 1 ↔ f.IsHomogeneous 1 ∧ ∀ m : I →₀ ℕ, 0 ≤ f.coeff m :=
  isLorentzian_of_le_one le_rfl

/-- Nonnegative constants are Lorentzian of degree $0$. -/
theorem isLorentzian_C_of_nonneg {c : K} (hc : 0 ≤ c) :
    (C c : MvPolynomial I K).IsLorentzian 0 := by
  classical
  refine isLorentzian_zero_iff.mpr ⟨isHomogeneous_C I c, fun m ↦ ?_⟩
  rw [coeff_C]; split_ifs <;> [exact hc; exact le_rfl]

/-- Characterization of degree-$2$ Lorentzian polynomials via Hessian signature and M-convexity. -/
theorem isLorentzian_two_iff {f : MvPolynomial I K} :
    f.IsLorentzian 2 ↔ f.IsHomogeneous 2 ∧ (∀ m : I →₀ ℕ, 0 ≤ f.coeff m) ∧
      (scalarHessian f).HasLorentzianSignature ∧ IsMConvex (f.support : Set (I →₀ ℕ)) := by
  refine ⟨fun hf ↦ ⟨hf.isHomogeneous, hf.coeff_nonneg, by simpa using hf.1.2.2 0 (by simp),
    hf.isMConvex_support⟩, fun ⟨hh, hnn, hH, hM⟩ ↦ ⟨⟨hh, hnn, fun α hα ↦ ?_⟩, hM⟩⟩
  have hα0 : α = 0 := (Finsupp.degree_eq_zero_iff α).mp
    (by rw [Finsupp.degree_apply]; change α.sum (fun _ k ↦ k) = 0; omega)
  simpa [hα0] using hH

/-- Failure of $\mathrm{M}$-convexity of the support obstructs Lorentzianity in every degree. -/
theorem not_isLorentzian_of_not_isMConvex {d : ℕ} {f : MvPolynomial I K}
    (h : ¬ IsMConvex (f.support : Set (I →₀ ℕ))) : ¬ f.IsLorentzian d :=
  fun hf ↦ h hf.isMConvex_support
end LorentzianBasic

section LorentzianOrdered
variable {I K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Fintype I]

private lemma hasLorentzianSignature_of_quad_eq_smul_comp {J : Type*} [Fintype J]
    [DecidableEq I] [DecidableEq J] {H₁ : Matrix I I K} {H₂ : Matrix J J K}
    (h₁ : H₁.HasLorentzianSignature) {c : K} (hc : 0 ≤ c) (L : (J → K) →ₗ[K] (I → K))
    (hQ : ∀ x : J → K, H₂.toQuadraticForm' x = c * H₁.toQuadraticForm' (L x)) :
    H₂.HasLorentzianSignature := by
  rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
    QuadraticForm.hasLorentzianBound_iff_exists_ker] at h₁ ⊢
  obtain ⟨φ, hφ⟩ := h₁
  exact ⟨φ.comp L, fun w hw ↦ hQ w ▸ mul_nonpos_of_nonneg_of_nonpos hc (hφ (L w) hw)⟩

private lemma hasLorentzianSignature_scalarHessian_of_eval_eq {J : Type*} [Fintype J]
    {f : MvPolynomial I K} {g : MvPolynomial J K} (hf : f.IsHomogeneous 2) (hg : g.IsHomogeneous 2)
    (hH : (scalarHessian f).HasLorentzianSignature) {c : K} (hc : 0 ≤ c)
    (L : (J → K) →ₗ[K] (I → K)) (heval : ∀ x : J → K, eval x g = c * eval (L x) f) :
    (scalarHessian g).HasLorentzianSignature := by
  classical
  refine hasLorentzianSignature_of_quad_eq_smul_comp hH hc L fun x ↦ ?_
  rw [scalarHessian_toQuadraticForm'_eq_two_mul_eval hg x,
    scalarHessian_toQuadraticForm'_eq_two_mul_eval hf (L x), heval x]; ring

/-- The zero polynomial is Lorentzian of every degree $d$. -/
theorem isLorentzian_zero (d : ℕ) : (0 : MvPolynomial I K).IsLorentzian d := by
  classical
  refine ⟨⟨isHomogeneous_zero I K d, fun _ ↦ le_rfl, fun α _ ↦ ?_⟩, by simp⟩
  rw [show scalarHessian (MvPolynomial.iterPDeriv α (0 : MvPolynomial I K)) = 0 by
    ext i j; simp [scalarHessian_apply], Matrix.hasLorentzianSignature_iff]
  have := (QuadraticForm.forall_nonpos_iff_sigPos_eq_zero
    (0 : Matrix I I K).toQuadraticForm').mp fun x ↦ by simp [Matrix.toQuadraticForm'_apply]
  omega

/-- Every coordinate variable $X_i$ is Lorentzian of degree $1$. -/
theorem isLorentzian_X (i : I) : (X i : MvPolynomial I K).IsLorentzian 1 := by
  classical
  refine isLorentzian_one_iff.mpr ⟨isHomogeneous_X K i, fun m ↦ ?_⟩
  rw [coeff_X]; split_ifs <;> [exact zero_le_one; exact le_rfl]

/-- Nonnegative scalar multiplication preserves Lorentzianity. -/
theorem IsLorentzian.smul_of_nonneg {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d)
    {c : K} (hc : 0 ≤ c) : (c • f).IsLorentzian d := by
  classical
  have hM : IsMConvex (((c • f).support : Set (I →₀ ℕ))) := by
    by_cases hc0 : c = 0
    · subst hc0; simp
    · convert hf.isMConvex_support using 1; ext m; simp [hc0]
  refine ⟨⟨(homogeneousSubmodule I K d).smul_mem c hf.isHomogeneous,
    fun m ↦ mul_nonneg hc (hf.coeff_nonneg m), fun α hα ↦ ?_⟩, hM⟩
  rw [show scalarHessian (MvPolynomial.iterPDeriv α (c • f)) =
      c • scalarHessian (MvPolynomial.iterPDeriv α f) by ext i j; simp [scalarHessian_apply]]
  exact hasLorentzianSignature_of_quad_eq_smul_comp (hf.1.2.2 α hα) hc LinearMap.id
    fun x ↦ by simp [Matrix.toQuadraticForm'_apply]

/-- Partial differentiation lowers the degree of a Lorentzian polynomial by $1$. -/
theorem IsLorentzian.pderiv {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) (i : I) :
    (MvPolynomial.pderiv i f).IsLorentzian (d - 1) := by
  classical
  refine ⟨⟨hf.isHomogeneous.pderiv (i := i), fun m ↦ ?_, fun α hα ↦ ?_⟩,
    hf.isMConvex_support.pderiv i⟩
  · rw [coeff_pderiv]; exact mul_nonneg (hf.coeff_nonneg _) (by positivity)
  · rw [show MvPolynomial.iterPDeriv α (MvPolynomial.pderiv i f) =
        MvPolynomial.iterPDeriv (α + Finsupp.single i 1) f by
      rw [iterPDeriv_add, mul_apply_eq_comp, iterPDeriv_single, pow_one]; rfl]
    exact hf.1.2.2 (α + Finsupp.single i 1) (by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
      omega)

/-- Iterated partial differentiation preserves Lorentzianity. -/
theorem IsLorentzian.iterPDeriv {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d)
    (α : I →₀ ℕ) : (MvPolynomial.iterPDeriv α f).IsLorentzian (d - α.sum fun _ k ↦ k) := by
  induction α using finsupp_unit_induction with
  | h0 => simpa using hf
  | hstep _ i ih =>
    rw [iterPDeriv_add_single, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ← Nat.sub_sub]; exact ih.pderiv i

/-- **Inductive Characterization of Lorentzian Polynomials of Degree $\ge 3$**. -/
theorem isLorentzian_succ_succ_succ_iff {d : ℕ} {f : MvPolynomial I K} :
    f.IsLorentzian (d + 3) ↔ f.IsHomogeneous (d + 3) ∧ IsMConvex (f.support : Set (I →₀ ℕ)) ∧
      ∀ i : I, (MvPolynomial.pderiv i f).IsLorentzian (d + 2) := by
  classical
  refine ⟨fun hf ↦ ⟨hf.isHomogeneous, hf.isMConvex_support, fun i ↦ hf.pderiv i⟩,
    fun ⟨hh, hM, hp⟩ ↦ ?_⟩
  have hnn : ∀ m : I →₀ ℕ, 0 ≤ f.coeff m := fun m ↦ by
    by_cases hdeg : m.degree = d + 3
    · obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr
        (show m ≠ 0 from fun h0 ↦ by rw [h0, map_zero] at hdeg; omega)
      have hmi_pos : 0 < m i := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp)
      have hpd := (hp i).coeff_nonneg (m - Finsupp.single i 1)
      rw [coeff_pderiv, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hmi_pos),
        Finsupp.tsub_apply, Finsupp.single_eq_same,
        show ((m i - 1 : ℕ) : K) + 1 = (m i : K) by norm_cast; omega] at hpd
      exact nonneg_of_mul_nonneg_left hpd (Nat.cast_pos.mpr hmi_pos)
    · rw [hh.coeff_eq_zero hdeg]
  refine ⟨⟨hh, hnn, fun α hα ↦ ?_⟩, hM⟩
  obtain ⟨i, hi_supp⟩ := Finsupp.support_nonempty_iff.mpr
    (show α ≠ 0 from fun h0 ↦ by rw [h0, Finsupp.sum_zero_index] at hα; omega)
  have hle : Finsupp.single i 1 ≤ α :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi_supp))
  have hsum : ((α - Finsupp.single i 1).sum fun _ k ↦ k) + 2 = d + 2 := by
    have h := congr_arg (fun γ : I →₀ ℕ ↦ γ.sum fun _ k ↦ k) (tsub_add_cancel_of_le hle)
    rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl] at h
    omega
  rw [show MvPolynomial.iterPDeriv α f =
      MvPolynomial.iterPDeriv (α - Finsupp.single i 1) (MvPolynomial.pderiv i f) by
    conv_lhs => rw [← tsub_add_cancel_of_le hle]
    rw [iterPDeriv_add, mul_apply_eq_comp, iterPDeriv_single, pow_one]; rfl]
  exact (hp i).1.2.2 (α - Finsupp.single i 1) hsum

/-- Inductive characterization of Lorentzian polynomials of degree $d > 2$. -/
theorem isLorentzian_of_two_lt_iff {d : ℕ} (hd : 2 < d) {f : MvPolynomial I K} :
    f.IsLorentzian d ↔ f.IsHomogeneous d ∧ IsMConvex (f.support : Set (I →₀ ℕ)) ∧
      ∀ i : I, (MvPolynomial.pderiv i f).IsLorentzian (d - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d by omega)
  rw [add_comm 3 k, show k + 3 - 1 = k + 2 by omega]; exact isLorentzian_succ_succ_succ_iff
end LorentzianOrdered
end MvPolynomial

/-- **Brändén–Huh Theorem for Matroids**: for every matroid $M$ on a finite ambient type $I$ and
every linearly ordered field $K$, $g_M \in K[x_i : i \in I]$ is Lorentzian of degree $r(M)$. -/
theorem Matroid.isLorentzian_basisGenPoly {I K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype I] (M : Matroid I) :
    (M.basisGenPoly K).IsLorentzian M.rank := by
  suffices h : ∀ r : ℕ, ∀ N : Matroid I, N.rank = r → (N.basisGenPoly K).IsLorentzian r from
    h M.rank M rfl
  intro r; refine Nat.strongRecOn r fun r ih N hr ↦ ?_
  have _ : N.Finite := ⟨Set.toFinite N.E⟩
  rcases r with _ | _ | _ | d
  · exact isLorentzian_zero_iff.mpr ⟨hr ▸ basisGenPoly_isHomogeneous N, coeff_basisGenPoly_nonneg N⟩
  · have hr1 : N.rank = 1 := hr
    exact isLorentzian_one_iff.mpr ⟨hr1 ▸ basisGenPoly_isHomogeneous N, coeff_basisGenPoly_nonneg N⟩
  · have hr2 : N.rank = 2 := hr
    exact isLorentzian_two_iff.mpr ⟨hr2 ▸ basisGenPoly_isHomogeneous N, coeff_basisGenPoly_nonneg N,
      hasLorentzianSignature_scalarHessian_basisGenPoly hr2, isMConvex_support_basisGenPoly N⟩
  · refine isLorentzian_succ_succ_succ_iff.mpr
      ⟨hr ▸ basisGenPoly_isHomogeneous N, isMConvex_support_basisGenPoly N, fun e ↦ ?_⟩
    by_cases he : N.IsNonloop e
    · rw [pderiv_basisGenPoly_of_isNonloop he]; have hrc := he.contractElem_rank_add_one_eq
      exact ih (d + 2) (by omega) (N.contract {e}) (by omega)
    · have h0 : MvPolynomial.pderiv e (N.basisGenPoly K) = 0 := by
        ext m; simp only [coeff_pderiv, AddMonoidAlgebra.coeff_zero, zero_apply,
          coeff_basisGenPoly_eq]
        split_ifs with hb
        · exact absurd (indep_singleton.mp (hb.1.indep.subset (Set.singleton_subset_iff.mpr
            (by simp [Finsupp.mem_support_iff])))) he
        · exact zero_mul _
      rw [h0]; exact isLorentzian_zero (d + 2)

/-! ### 4. Factorial Normalization Operator `MvPolynomial.normalizePoly` -/

namespace MvPolynomial
section NormalizePoly
variable {I K : Type*} [Field K]

/-- Factorial normalization $N(f) = \sum_{m \in \mathrm{supp}(f)} \frac{f_m}{m!} x^m$. -/
noncomputable def normalizePoly (f : MvPolynomial I K) : MvPolynomial I K :=
  ∑ m ∈ f.support, monomial m (f.coeff m / (m.prod fun _ k ↦ (k.factorial : K)))

lemma normalizePoly_def (f : MvPolynomial I K) : normalizePoly f =
    ∑ m ∈ f.support, monomial m (f.coeff m / (m.prod fun _ k ↦ (k.factorial : K))) := rfl

@[simp, grind =] theorem coeff_normalizePoly (f : MvPolynomial I K) (m : I →₀ ℕ) :
    (normalizePoly f).coeff m = f.coeff m / (m.prod fun _ k ↦ (k.factorial : K)) := by
  classical
  rw [normalizePoly_def, coeff_sum]; simp_rw [coeff_monomial]
  by_cases hm : m ∈ f.support
  · rw [Finset.sum_eq_single m (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
      (fun h ↦ absurd hm h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
  · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right_iff.mpr fun (h : m = b) ↦ absurd hb (h ▸ hm),
      notMem_support_iff.mp hm, zero_div]

@[simp] theorem normalizePoly_monomial (m : I →₀ ℕ) (a : K) :
    normalizePoly (monomial m a) = monomial m (a / (m.prod fun _ k ↦ (k.factorial : K))) := by
  classical
  ext n; rw [coeff_normalizePoly, coeff_monomial, coeff_monomial]
  split_ifs with h <;> [rw [h]; simp]

@[simp] theorem normalizePoly_zero : normalizePoly (0 : MvPolynomial I K) = 0 := by ext m; simp

@[simp] theorem normalizePoly_add (f g : MvPolynomial I K) :
    normalizePoly (f + g) = normalizePoly f + normalizePoly g := by ext m; simp [add_div]

@[simp] theorem normalizePoly_smul (c : K) (f : MvPolynomial I K) :
    normalizePoly (c • f) = c • normalizePoly f := by ext m; simp [mul_div_assoc]

@[simp] theorem normalizePoly_C (c : K) : normalizePoly (C c : MvPolynomial I K) = C c := by
  rw [← monomial_zero', normalizePoly_monomial, Finsupp.prod_zero_index, div_one]

@[simp] theorem normalizePoly_X (i : I) : normalizePoly (X i : MvPolynomial I K) = X i := by
  rw [X, normalizePoly_monomial, Finsupp.prod_single_index (by simp), Nat.factorial_one,
    Nat.cast_one, div_one]

@[simp] theorem support_normalizePoly [CharZero K] (f : MvPolynomial I K) :
    (normalizePoly f).support = f.support := by
  ext m; rw [mem_support_iff, mem_support_iff, coeff_normalizePoly, div_ne_zero_iff]
  exact and_iff_left (Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

/-- Factorial normalization preserves homogeneity of degree $d$. -/
theorem IsHomogeneous.normalizePoly {d : ℕ} {f : MvPolynomial I K} (hf : f.IsHomogeneous d) :
    (normalizePoly f).IsHomogeneous d := fun _ hm ↦
  hf fun h0 ↦ hm (by rw [coeff_normalizePoly, h0, zero_div])

/-- Factorial normalization preserves nonnegativity of coefficients. -/
theorem normalizePoly_coeff_nonneg [LinearOrder K] [IsStrictOrderedRing K]
    {f : MvPolynomial I K} (hf : ∀ m : I →₀ ℕ, 0 ≤ f.coeff m) (m : I →₀ ℕ) :
    0 ≤ (normalizePoly f).coeff m := by
  rw [coeff_normalizePoly]; exact div_nonneg (hf m) (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)

/-- Normalization fixes every squarefree (multiaffine) polynomial. -/
theorem normalizePoly_eq_self_of_squarefree {f : MvPolynomial I K}
    (hsq : ∀ m ∈ f.support, ∀ i : I, m i ≤ 1) : normalizePoly f = f := by
  ext m; rw [coeff_normalizePoly]
  by_cases hm : m ∈ f.support
  · rw [show (m.prod fun _ k ↦ (k.factorial : K)) = 1 from Finset.prod_eq_one fun i hi ↦ by
      have := Finsupp.mem_support_iff.mp hi; have := hsq m hm i; rw [show m i = 1 by omega]; simp,
      div_one]
  · rw [notMem_support_iff.mp hm, zero_div]
end NormalizePoly
end MvPolynomial

/-- Normalization fixes the basis-generating polynomial of every finite matroid. -/
theorem Matroid.normalizePoly_basisGenPoly {I K : Type*} [Field K] (M : Matroid I) [M.Finite] :
    normalizePoly (M.basisGenPoly K) = M.basisGenPoly K :=
  normalizePoly_eq_self_of_squarefree fun _ hm i ↦ coeff_basisGenPoly_le_one M hm i

/-! ### 5. Variable Operations Preserving Lorentzianity -/

namespace MvPolynomial
section VariableOperations

private lemma eval_aeval_eq {σ τ R : Type*} [CommSemiring R] (g : σ → MvPolynomial τ R)
    (x : τ → R) (f : MvPolynomial σ R) : eval x (aeval g f) = eval (fun i ↦ eval x (g i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp | add _ _ hp hq => simp [hp, hq] | mul_X _ _ hp => simp [hp]

variable {W I R : Type*} [CommSemiring R]

/-- Partial differentiation commutes with diagonal variable rescaling up to $C(c_i)$. -/
theorem _root_.PaperLib.MvPolynomial.pderiv_rescale (c : I → R) (i : I) (f : MvPolynomial I R) :
    MvPolynomial.pderiv i (rescale c f) = C (c i) * rescale c (MvPolynomial.pderiv i f) := by
  classical
  ext m; rw [coeff_pderiv, coeff_C_mul, coeff_rescale, coeff_rescale, coeff_pderiv]
  have hprod : (m + Finsupp.single i 1).prod (fun v e ↦ c v ^ e) =
      m.prod (fun v e ↦ c v ^ e) * c i := by
    rw [Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)]; simp
  rw [hprod]; ring

/-- Nonnegative diagonal variable rescaling preserves Lorentzianity. -/
theorem IsLorentzian.rescale {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] {c : I → K} (hc : ∀ i : I, 0 ≤ c i) {d : ℕ} {f : MvPolynomial I K}
    (hf : f.IsLorentzian d) : (MvPolynomial.rescale c f).IsLorentzian d := by
  have hM : ∀ g : MvPolynomial I K, IsMConvex (g.support : Set (I →₀ ℕ)) →
      IsMConvex ((MvPolynomial.rescale c g).support : Set (I →₀ ℕ)) := fun g hg ↦ by
    have hs : ((MvPolynomial.rescale c g).support : Set (I →₀ ℕ)) =
        {m ∈ (g.support : Set (I →₀ ℕ)) | ∀ i : I, m i ≠ 0 → c i ≠ 0} := by
      ext m; simp only [Finset.mem_coe, mem_support_iff, coeff_rescale, mul_ne_zero_iff,
        Finsupp.prod, Finset.prod_ne_zero_iff, Finsupp.mem_support_iff, ne_eq, pow_eq_zero_iff',
        not_and, Set.mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, fun i hi hci ↦ h1 i hi hci hi⟩,
        fun ⟨h2, h1⟩ ↦ ⟨fun i hi hci _ ↦ h1 i hi hci, h2⟩⟩
    exact hs ▸ hg.inter_supp_subset {i : I | c i ≠ 0}
  have hnn : ∀ g : MvPolynomial I K, (∀ m, 0 ≤ g.coeff m) →
      ∀ m, 0 ≤ (MvPolynomial.rescale c g).coeff m := fun g hg m ↦ by
    rw [coeff_rescale]
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hc i) _) (hg m)
  induction d generalizing f with
  | zero => exact isLorentzian_zero_iff.mpr ⟨hf.isHomogeneous.rescale c, hnn f hf.coeff_nonneg⟩
  | succ d ih =>
    rcases d with _ | _ | d
    · exact isLorentzian_one_iff.mpr ⟨hf.isHomogeneous.rescale c, hnn f hf.coeff_nonneg⟩
    · refine isLorentzian_two_iff.mpr ⟨hf.isHomogeneous.rescale c, hnn f hf.coeff_nonneg,
        ?_, hM f hf.isMConvex_support⟩
      let L : (I → K) →ₗ[K] (I → K) :=
        { toFun := fun x i ↦ c i * x i, map_add' := fun _ _ ↦ funext fun _ ↦ mul_add _ _ _,
          map_smul' := fun _ _ ↦ funext fun _ ↦ (by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
      refine hasLorentzianSignature_scalarHessian_of_eval_eq hf.isHomogeneous
        (hf.isHomogeneous.rescale c) (isLorentzian_two_iff.mp hf).2.2.1 zero_le_one L fun x ↦ ?_
      rw [one_mul, rescale_eq_aeval, eval_aeval_eq]; congr 1; simp [L]
    · refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨hf.isHomogeneous.rescale c, hM f hf.isMConvex_support, fun i ↦ ?_⟩
      rw [PaperLib.MvPolynomial.pderiv_rescale, ← smul_eq_C_mul]
      exact (ih (hf.pderiv i)).smul_of_nonneg (hc i)

/-- Fiber-sum variable blow-up along $\pi : W \to I$, sending
$X_i \mapsto \sum_{\pi(w) = i} X_w$. -/
noncomputable def blowUpVars [Fintype W] (π : W → I) : MvPolynomial I R →ₐ[R] MvPolynomial W R := by
  classical exact aeval fun i ↦ ∑ w ∈ Finset.univ.filter (fun w ↦ π w = i), X w

lemma blowUpVars_def [Fintype W] [DecidableEq I] (π : W → I) : blowUpVars (R := R) π =
    aeval fun i ↦ ∑ w ∈ Finset.univ.filter (fun w ↦ π w = i), X w := by
  unfold blowUpVars; congr 1; funext i
  exact Finset.sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ ↦ rfl

@[simp, grind =] theorem blowUpVars_X [Fintype W] [DecidableEq I] (π : W → I) (i : I) :
    blowUpVars (R := R) π (X i) = ∑ w ∈ Finset.univ.filter (fun w ↦ π w = i), X w := by
  rw [blowUpVars_def, aeval_X]

/-- Fiber-sum variable blow-up preserves homogeneity of degree $d$. -/
theorem IsHomogeneous.blowUpVars [Fintype W] (π : W → I) {d : ℕ} {f : MvPolynomial I R}
    (hf : f.IsHomogeneous d) : (blowUpVars π f).IsHomogeneous d := by
  classical
  rw [blowUpVars_def]
  simpa [one_mul] using hf.aeval _ fun _ ↦ IsHomogeneous.sum _ _ _ fun w _ ↦ isHomogeneous_X R w

private lemma coeff_blowUpVars_mul_X [Fintype W] [DecidableEq I] [DecidableEq W]
    (π : W → I) (p : MvPolynomial I R) (i : I) (m : W →₀ ℕ) :
    (blowUpVars π (p * X i)).coeff m = ∑ w ∈ Finset.univ.filter (fun w ↦ π w = i),
      if w ∈ m.support then (blowUpVars π p).coeff (m - Finsupp.single w 1) else 0 := by
  rw [map_mul, blowUpVars_X, Finset.mul_sum, coeff_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ coeff_mul_X' _ _ _

/-- Multinomial coefficient factorization for `MvPolynomial.blowUpVars`. -/
theorem coeff_blowUpVars [Fintype W] (π : W → I) (f : MvPolynomial I R) (m : W →₀ ℕ) :
    (blowUpVars π f).coeff m =
      f.coeff (m.mapDomain π) * (blowUpVars π (monomial (m.mapDomain π) 1)).coeff m := by
  classical
  have hzero : ∀ (β : I →₀ ℕ) (n : W →₀ ℕ), n.mapDomain π ≠ β →
      (blowUpVars (R := R) π (monomial β 1)).coeff n = 0 := by
    intro β; induction β using finsupp_unit_induction with
    | h0 => intro n hn; simp [monomial_zero', coeff_one,
        show n ≠ 0 from fun h ↦ hn (h ▸ Finsupp.mapDomain_zero)]
    | hstep β i ih =>
      intro n hn; rw [show monomial (β + Finsupp.single i 1) (1 : R) = monomial β 1 * X i by
        rw [X, monomial_mul_monomial, mul_one], coeff_blowUpVars_mul_X]
      refine Finset.sum_eq_zero fun w hw ↦ ?_; split_ifs with hmem
      · refine ih _ fun heq ↦ hn ?_
        have h := congr_arg (Finsupp.mapDomain π) (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr
          (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hmem)))).symm
        rwa [Finsupp.mapDomain_add, Finsupp.mapDomain_single, heq,
          (Finset.mem_filter.mp hw).2] at h
      · rfl
  induction f using MvPolynomial.induction_on' with
  | monomial β c =>
    rw [show (blowUpVars π (monomial β c)).coeff m = c * (blowUpVars π (monomial β 1)).coeff m by
      rw [show monomial β c = C c * monomial β 1 by rw [C_mul_monomial, mul_one],
        map_mul, algHom_C, algebraMap_eq, coeff_C_mul], coeff_monomial]
    by_cases hβ : m.mapDomain π = β
    · subst hβ; simp
    · simp only [hβ, ↓reduceIte, zero_mul]; rw [hzero β m hβ, mul_zero]
  | add _ _ hp hq => simp [map_add, hp, hq, add_mul]

/-- Chain rule for partial differentiation of `MvPolynomial.blowUpVars`. -/
theorem pderiv_blowUpVars [Fintype W] (π : W → I) (w : W) (f : MvPolynomial I R) :
    MvPolynomial.pderiv w (blowUpVars π f) = blowUpVars π (MvPolynomial.pderiv (π w) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp [blowUpVars_def] | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ j hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]; congr 2
    rw [blowUpVars_X, map_sum, pderiv_X]; by_cases hji : j = π w
    · subst hji
      have hmem : w ∈ Finset.univ.filter (fun w' ↦ π w' = π w) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩
      rw [Finset.sum_eq_single w (fun _ _ hw' ↦ pderiv_X_of_ne hw') (fun h ↦ absurd hmem h)]; simp
    · rw [Finset.sum_eq_zero fun w' hw' ↦ pderiv_X_of_ne fun h ↦
          hji ((Finset.mem_filter.mp hw').2.symm.trans (congrArg π h)),
        Pi.single_eq_of_ne hji, map_zero]

/-- Fiber-sum variable blow-up preserves Lorentzianity. -/
theorem IsLorentzian.blowUpVars {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype W] [Fintype I] (π : W → I) {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) :
    (MvPolynomial.blowUpVars π f).IsLorentzian d := by
  classical
  have hmn_nn : ∀ (β : I →₀ ℕ) (m : W →₀ ℕ),
      0 ≤ (MvPolynomial.blowUpVars (R := K) π (monomial β 1)).coeff m := by
    intro β; induction β using finsupp_unit_induction with
    | h0 => intro m; simp only [monomial_zero', map_one, coeff_one]
            split_ifs <;> [exact zero_le_one; exact le_rfl]
    | hstep β i ih =>
      intro m; rw [show monomial (β + Finsupp.single i 1) (1 : K) = monomial β 1 * X i by
        rw [X, monomial_mul_monomial, mul_one], coeff_blowUpVars_mul_X]
      exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact ih _; exact le_rfl]
  have hmn_pos : ∀ m : W →₀ ℕ,
      0 < (MvPolynomial.blowUpVars (R := K) π (monomial (m.mapDomain π) 1)).coeff m := by
    intro m; induction m using finsupp_unit_induction with
    | h0 => simp [monomial_zero']
    | hstep m w₀ ih =>
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single,
        show monomial (m.mapDomain π + Finsupp.single (π w₀) 1) (1 : K) =
          monomial (m.mapDomain π) 1 * X (π w₀) by rw [X, monomial_mul_monomial, mul_one],
        coeff_blowUpVars_mul_X]
      have hw₀ : w₀ ∈ (m + Finsupp.single w₀ 1).support := by
        rw [Finsupp.mem_support_iff, add_apply, Finsupp.single_eq_same]; omega
      let g : W → K := fun w ↦ if w ∈ (m + Finsupp.single w₀ 1).support then
        (MvPolynomial.blowUpVars (R := K) π (monomial (m.mapDomain π) 1)).coeff
          (m + Finsupp.single w₀ 1 - Finsupp.single w 1) else 0
      exact (show 0 < g w₀ by simpa [g, hw₀] using ih).trans_le (Finset.single_le_sum (f := g)
        (fun _ _ ↦ by simp only [g]; split_ifs <;> [exact hmn_nn _ _; exact le_rfl])
        (Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, rfl⟩))
  have hM : ∀ g : MvPolynomial I K, IsMConvex (g.support : Set (I →₀ ℕ)) →
      IsMConvex ((MvPolynomial.blowUpVars π g).support : Set (W →₀ ℕ)) := fun g hg ↦ by
    have hs : ((MvPolynomial.blowUpVars π g).support : Set (W →₀ ℕ)) =
        {m : W →₀ ℕ | m.mapDomain π ∈ (g.support : Set (I →₀ ℕ))} := Set.ext fun m ↦ by
      rw [Finset.mem_coe, mem_support_iff, Set.mem_ofPred_eq, Finset.mem_coe, mem_support_iff,
        coeff_blowUpVars, mul_ne_zero_iff]; exact and_iff_left (hmn_pos m).ne'
    exact hs ▸ hg.comap_mapDomain π
  have hnn : ∀ g : MvPolynomial I K, (∀ m, 0 ≤ g.coeff m) →
      ∀ m, 0 ≤ (MvPolynomial.blowUpVars π g).coeff m := fun g hg m ↦ by
    rw [coeff_blowUpVars]; exact mul_nonneg (hg _) (hmn_nn _ _)
  induction d generalizing f with
  | zero => exact isLorentzian_zero_iff.mpr ⟨hf.isHomogeneous.blowUpVars π, hnn f hf.coeff_nonneg⟩
  | succ d ih =>
    rcases d with _ | _ | d
    · exact isLorentzian_one_iff.mpr ⟨hf.isHomogeneous.blowUpVars π, hnn f hf.coeff_nonneg⟩
    · refine isLorentzian_two_iff.mpr ⟨hf.isHomogeneous.blowUpVars π, hnn f hf.coeff_nonneg,
        ?_, hM f hf.isMConvex_support⟩
      let L : (W → K) →ₗ[K] (I → K) :=
        { toFun := fun x i ↦ ∑ w ∈ Finset.univ.filter (fun w ↦ π w = i), x w
          map_add' := fun _ _ ↦ funext fun _ ↦ Finset.sum_add_distrib
          map_smul' := fun _ _ ↦ funext fun _ ↦ by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum] }
      refine hasLorentzianSignature_scalarHessian_of_eval_eq hf.isHomogeneous
        (hf.isHomogeneous.blowUpVars π) (isLorentzian_two_iff.mp hf).2.2.1 zero_le_one L fun x ↦ ?_
      rw [one_mul, blowUpVars_def, eval_aeval_eq]
      exact congrArg (fun v ↦ eval v _) (funext fun i ↦ by simp [L])
    · refine isLorentzian_succ_succ_succ_iff.mpr
        ⟨hf.isHomogeneous.blowUpVars π, hM f hf.isMConvex_support, fun w ↦ ?_⟩
      rw [pderiv_blowUpVars]; exact ih (hf.pderiv (π w))

/-- Injective variable renaming preserves Lorentzianity. -/
theorem IsLorentzian.rename_injective {J K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype I] [Fintype J] {σ : I → J} (hσ : Function.Injective σ)
    {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) : (rename σ f).IsLorentzian d := by
  classical
  by_cases hI : Nonempty I
  · obtain ⟨i₀⟩ := hI
    let π : J → I := fun j ↦ if h : ∃ i, σ i = j then Classical.choose h else i₀
    let c : J → K := fun j ↦ if j ∈ Set.range σ then 1 else 0
    have hπ : ∀ k, π (σ k) = k := fun k ↦ by
      have hex : ∃ u, σ u = σ k := ⟨k, rfl⟩
      simp only [π, hex, ↓reduceDIte]; exact hσ (Classical.choose_spec hex)
    have heq : rename σ f = MvPolynomial.rescale c (MvPolynomial.blowUpVars π f) := by
      refine AlgHom.congr_fun (algHom_ext (f := rename (R := K) σ)
        (g := (MvPolynomial.rescale c).comp (MvPolynomial.blowUpVars π)) fun i ↦ ?_) f
      simp only [AlgHom.coe_comp, Function.comp_apply, rename_X, blowUpVars_X, map_sum, rescale_X]
      have hmem : σ i ∈ Finset.univ.filter (fun w : J ↦ π w = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ i⟩
      rw [Finset.sum_eq_single (σ i) (fun w hw hne ↦ ?_) (fun h ↦ absurd hmem h)]
      · simp [c]
      · by_cases hwr : w ∈ Set.range σ
        · obtain ⟨k, rfl⟩ := hwr
          exact absurd (congrArg σ ((hπ k).symm.trans (Finset.mem_filter.mp hw).2)) hne
        · simp only [c, hwr, ↓reduceIte, map_zero, zero_mul]
    rw [heq]; exact (hf.blowUpVars π).rescale fun j ↦ by simp only [c]; split_ifs <;> positivity
  · have hf0 : f = C (f.coeff 0) := by
      ext m; rw [coeff_C]; have hm0 : m = 0 := Finsupp.ext fun i ↦ False.elim (hI ⟨i⟩)
      subst hm0; simp
    rw [hf0, rename_C]; by_cases hc : f.coeff 0 = 0
    · rw [hc, map_zero]; exact isLorentzian_zero d
    · have hd0 : d = 0 := by
        simpa using hf.isHomogeneous.degree_eq_sum_deg_support (s := 0) (mem_support_iff.mpr hc)
      subst hd0; exact isLorentzian_C_of_nonneg (hf.coeff_nonneg 0)

/-- Bijective variable renaming along `e : I ≃ J` preserves Lorentzianity. -/
theorem IsLorentzian.rename_equiv {J K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype I] [Fintype J] (e : I ≃ J)
    {d : ℕ} {f : MvPolynomial I K} (hf : f.IsLorentzian d) : (rename e f).IsLorentzian d :=
  hf.rename_injective e.injective

/-- Restricting variables along an injection $\sigma : J \to I$ (setting variables outside
`Set.range σ` to $0$) preserves Lorentzianity. -/
theorem IsLorentzian.killCompl {J K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Fintype I] [Fintype J] {σ : J → I} (hσ : Function.Injective σ) {d : ℕ}
    {f : MvPolynomial I K} (hf : f.IsLorentzian d) :
    (MvPolynomial.killCompl hσ f).IsLorentzian d := by
  classical
  have heq : MvPolynomial.killCompl (R := K) hσ = MvPolynomial.blowUpVars σ := by
    refine algHom_ext fun i ↦ ?_
    rw [MvPolynomial.killCompl, aeval_X, blowUpVars_X]
    by_cases hi : i ∈ Set.range σ
    · simp only [hi, ↓reduceDIte]
      set j : J := (Equiv.ofInjective σ hσ).symm ⟨i, hi⟩
      have hσj : σ j = i :=
        congrArg Subtype.val ((Equiv.ofInjective σ hσ).apply_symm_apply ⟨i, hi⟩)
      have hmem : j ∈ Finset.univ.filter (fun w : J ↦ σ w = i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ j, hσj⟩
      exact (Finset.sum_eq_single j
        (fun w hw hne ↦ absurd (hσ ((Finset.mem_filter.mp hw).2.trans hσj.symm)) hne)
        (fun hnot ↦ absurd hmem hnot)).symm
    · simp only [hi, ↓reduceDIte]
      exact (Finset.sum_eq_zero fun w hw ↦ absurd ⟨w, (Finset.mem_filter.mp hw).2⟩ hi).symm
  rw [heq]; exact hf.blowUpVars σ
end VariableOperations

section BivariateLorentzian

/-- For a nonnegative sequence $b : \mathrm{Fin}\, (d + 1) \to R$ over a linearly ordered
commutative semiring, $\mathrm{supp}(F_b)$ is $\mathrm{M}$-convex if and only if $b$ has no
internal zeros. -/
theorem isMConvex_support_bivarHomogenize_iff {R : Type*} [CommSemiring R] [LinearOrder R]
    {d : ℕ} {b : Fin (d + 1) → R} (hb : ∀ i, 0 ≤ b i) :
    IsMConvex ((bivarHomogenize d b).support : Set (Fin 2 →₀ ℕ)) ↔
      HasNoInternalZerosFin b := by
  refine ⟨fun hM i j k hij hjk hi hk ↦ ?_, fun hnoz α hα β hβ u hβu ↦ ?_⟩
  · have hstep : ∀ n : ℕ, i.val ≤ n → (hnk : n ≤ k.val) →
        0 < b ⟨n, lt_of_le_of_lt hnk k.isLt⟩ := by
      intro n hin
      induction n, hin using Nat.le_induction with
      | base =>
        intro _
        simpa using hi
      | succ m him ih =>
        intro hmk
        have hm_pos : 0 < b ⟨m, lt_of_le_of_lt (Nat.le_of_succ_le hmk) k.isLt⟩ :=
          ih (Nat.le_of_succ_le hmk)
        let β : Fin 2 →₀ ℕ := Finsupp.single 0 m + Finsupp.single 1 (d - m)
        let α : Fin 2 →₀ ℕ := Finsupp.single 0 k.val + Finsupp.single 1 (d - k.val)
        have hβ_mem : β ∈ ((bivarHomogenize d b).support : Set (Fin 2 →₀ ℕ)) :=
          Finset.mem_coe.mpr
            (mem_support_bivarHomogenize_iff.mpr ⟨⟨m, by omega⟩, hm_pos.ne', rfl⟩)
        have hα_mem : α ∈ ((bivarHomogenize d b).support : Set (Fin 2 →₀ ℕ)) :=
          Finset.mem_coe.mpr (mem_support_bivarHomogenize_iff.mpr ⟨k, hk.ne', rfl⟩)
        have hlt1 : α 1 < β 1 := by
          have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
          have hα1 : α 1 = d - k.val := by simp [α]
          have hβ1 : β 1 = d - m := by simp [β]
          omega
        obtain ⟨v, hβv, hmem⟩ := hM β hβ_mem α hα_mem 1 hlt1
        have hv0 : v = 0 := by
          fin_cases v
          · rfl
          · exact False.elim ((lt_asymm hlt1) hβv)
        subst hv0
        have heq : β - Finsupp.single 1 1 + Finsupp.single 0 1 =
            Finsupp.single 0 (m + 1) + Finsupp.single 1 (d - (m + 1)) := by
          have hk_le : k.val ≤ d := Nat.lt_succ_iff.mp k.isLt
          ext w
          fin_cases w
          · simp [β]
          · suffices d - m - 1 = d - (m + 1) by simpa [β] using this
            omega
        rw [heq] at hmem
        have hne : b ⟨m + 1, lt_of_le_of_lt hmk k.isLt⟩ ≠ 0 := by
          have hc := mem_support_iff.mp (Finset.mem_coe.mp hmem)
          rwa [coeff_bivarHomogenize_pair d b ⟨m + 1, lt_of_le_of_lt hmk k.isLt⟩] at hc
        exact lt_of_le_of_ne (hb _) hne.symm
    simpa using hstep j.val (Fin.le_iff_val_le_val.mp hij) (Fin.le_iff_val_le_val.mp hjk)
  · obtain ⟨r, hr_ne, rfl⟩ := mem_support_bivarHomogenize_iff.mp (Finset.mem_coe.mp hα)
    obtain ⟨s, hs_ne, rfl⟩ := mem_support_bivarHomogenize_iff.mp (Finset.mem_coe.mp hβ)
    have hr_pos : 0 < b r := lt_of_le_of_ne (hb r) hr_ne.symm
    have hs_pos : 0 < b s := lt_of_le_of_ne (hb s) hs_ne.symm
    have hr_le : r.val ≤ d := Nat.lt_succ_iff.mp r.isLt
    have hs_le : s.val ≤ d := Nat.lt_succ_iff.mp s.isLt
    fin_cases u
    · have hsr : s.val < r.val := by simpa using hβu
      have hmid_pos : 0 < b ⟨r.val - 1, by omega⟩ :=
        hnoz (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) hs_pos hr_pos
      refine ⟨1, ?_, Finset.mem_coe.mpr (mem_support_bivarHomogenize_iff.mpr
        ⟨⟨r.val - 1, by omega⟩, hmid_pos.ne', ?_⟩)⟩
      · suffices d - r.val < d - s.val by simpa using this
        omega
      · ext w
        fin_cases w
        · simp
        · suffices d - r.val + 1 = d - (r.val - 1) by simpa using this
          omega
    · have hrs : r.val < s.val := by
        have hlt : d - s.val < d - r.val := by simpa using hβu
        omega
      have hmid_pos : 0 < b ⟨r.val + 1, by omega⟩ :=
        hnoz (Fin.mk_le_mk.mpr (by omega)) (Fin.mk_le_mk.mpr (by omega)) hr_pos hs_pos
      refine ⟨0, by simpa using hrs, Finset.mem_coe.mpr (mem_support_bivarHomogenize_iff.mpr
        ⟨⟨r.val + 1, by omega⟩, hmid_pos.ne', ?_⟩)⟩
      ext w
      fin_cases w
      · simp
      · suffices d - r.val - 1 = d - (r.val + 1) by simpa using this
        omega

/-- **Exact Bivariate Lorentzian Characterization**: for a nonnegative sequence
$b : \mathrm{Fin}\, (d + 1) \to K$ over a linearly ordered field $K$, its degree-$d$ bivariate
homogenization is Lorentzian of degree $d$ if and only if $b$ is ultra-log-concave of order $d$ and
has no internal zeros. -/
theorem isLorentzian_bivarHomogenize_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {b : Fin (d + 1) → K} (hb : ∀ i, 0 ≤ b i) :
    (bivarHomogenize d b).IsLorentzian d ↔
      IsUltraLogConcaveFin b ∧ HasNoInternalZerosFin b := by
  rw [isLorentzian_iff, hasLorentzianQuadDerivs_bivarHomogenize_iff hb,
    isMConvex_support_bivarHomogenize_iff hb]

/-- If the degree-$d$ bivariate homogenization of $b : \mathrm{Fin}\, (d + 1) \to K$ over a linearly
ordered field $K$ is Lorentzian of degree $d$, then $b$ is entrywise nonnegative, ultra-log-concave
of order $d$, and free of internal zeros. -/
theorem isUltraLogConcaveFin_of_isLorentzian_bivarHomogenize {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {d : ℕ} {b : Fin (d + 1) → K}
    (hf : (bivarHomogenize d b).IsLorentzian d) :
    (∀ i, 0 ≤ b i) ∧ IsUltraLogConcaveFin b ∧ HasNoInternalZerosFin b := by
  have hb : ∀ i : Fin (d + 1), 0 ≤ b i := fun i ↦ by
    rw [← coeff_bivarHomogenize_pair d b i]
    exact hf.coeff_nonneg _
  exact ⟨hb, (isLorentzian_bivarHomogenize_iff hb).mp hf⟩

end BivariateLorentzian

/-! ### 6. Non-Lorentzianity Criteria and Concrete Witnesses -/

section Witnesses
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Failure of ultra-log-concavity of $b$ obstructs Lorentzianity of `bivarHomogenize d b`. -/
theorem not_isLorentzian_bivarHomogenize_of_not_isUltraLogConcaveFin {d : ℕ}
    {b : Fin (d + 1) → K} (hb : ∀ i, 0 ≤ b i) (h : ¬ IsUltraLogConcaveFin b) :
    ¬ (bivarHomogenize d b).IsLorentzian d :=
  fun hf ↦ h ((hasLorentzianQuadDerivs_bivarHomogenize_iff hb).mp hf.hasLorentzianQuadDerivs)

/-- Positive witness: $X_0 X_1 \in K[x_0, x_1]$ is Lorentzian of degree $2$. -/
theorem isLorentzian_X_mul_X_finTwo : ((X 0 : MvPolynomial (Fin 2) K) * X 1).IsLorentzian 2 := by
  have heq : (X 0 : MvPolynomial (Fin 2) K) * X 1 = bivarHomogenize 2 ![0, 1, 0] := by
    rw [bivarHomogenize_def, Fin.sum_univ_three]; simp [pow_one]
  have hulc : IsUltraLogConcaveFin (![0, 1, 0] : Fin 3 → K) := by
    rw [isUltraLogConcaveFin_iff]; intro k hk; have hk0 : k = 0 := by omega
    subst hk0; change ((Nat.choose 2 1 : K) ^ 2) * (0 * 0) ≤
      (Nat.choose 2 0 : K) * (Nat.choose 2 2 : K) * 1 ^ 2; simp
  have hsupp : (((X 0 : MvPolynomial (Fin 2) K) * X 1).support : Set (Fin 2 →₀ ℕ)) =
      {Finsupp.single 0 1 + Finsupp.single 1 1} := by
    rw [X, X, monomial_mul_monomial, mul_one, support_monomial,
      ite_eq_right_iff.mpr fun h ↦ absurd h one_ne_zero, Finset.coe_singleton]
  exact ⟨heq ▸ (hasLorentzianQuadDerivs_bivarHomogenize_iff (fun i ↦ by fin_cases i <;> simp)).mpr
    hulc, hsupp ▸ isMConvex_singleton _⟩

/-- Negative witness: $X_0^2 + X_0 X_1 + X_1^2 \in K[x_0, x_1]$ is not Lorentzian of degree $2$. -/
theorem not_isLorentzian_completeHomog_finTwo :
    ¬ ((X 0 : MvPolynomial (Fin 2) K) ^ 2 + X 0 * X 1 + X 1 ^ 2).IsLorentzian 2 := by
  have heq : (X 0 : MvPolynomial (Fin 2) K) ^ 2 + X 0 * X 1 + X 1 ^ 2 =
      bivarHomogenize 2 ![1, 1, 1] := by
    rw [bivarHomogenize_def, Fin.sum_univ_three]; simp [pow_one]; ring
  rw [heq]; refine not_isLorentzian_bivarHomogenize_of_not_isUltraLogConcaveFin
    (fun i ↦ by fin_cases i <;> simp) fun h ↦ ?_
  have h0 := (isUltraLogConcaveFin_iff.mp h) 0 le_rfl
  change ((Nat.choose 2 1 : K) ^ 2) * (1 * 1) ≤ (Nat.choose 2 0 : K) * (Nat.choose 2 2 : K) * 1 ^ 2
    at h0
  rw [show Nat.choose 2 1 = 2 by rfl, Nat.choose_zero_right, Nat.choose_self] at h0; norm_num at h0
end Witnesses
end MvPolynomial

/-- Positive witness: $\{(2, 0), (1, 1), (0, 2)\} \subseteq (\mathrm{Fin}\, 2 \to_0 \mathbb{N})$
is $\mathrm{M}$-convex. -/
theorem isMConvex_finTwo_quad_full :
    IsMConvex ({Finsupp.single (0 : Fin 2) 2,
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
      Finsupp.single (1 : Fin 2) 2} : Set (Fin 2 →₀ ℕ)) := by
  have hset : ({Finsupp.single (0 : Fin 2) 2,
      Finsupp.single (0 : Fin 2) 1 + Finsupp.single (1 : Fin 2) 1,
      Finsupp.single (1 : Fin 2) 2} : Set (Fin 2 →₀ ℕ)) = {a : Fin 2 →₀ ℕ | a.degree = 2} := by
    ext a; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
      Finsupp.degree_eq_sum, Fin.sum_univ_two]
    refine ⟨by rintro (rfl | rfl | rfl) <;> simp, fun h ↦ ?_⟩
    rcases (by omega : (a 0 = 2 ∧ a 1 = 0) ∨ (a 0 = 1 ∧ a 1 = 1) ∨ (a 0 = 0 ∧ a 1 = 2)) with
      ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      [left; (right; left); (right; right)] <;> (ext k; fin_cases k <;> simp [h0, h1])
  rw [hset]; exact isMConvex_degree_eq 2

/-- Negative witness: $\{(2, 0), (0, 2)\} \subseteq (\mathrm{Fin}\, 2 \to_0 \mathbb{N})$ is not
$\mathrm{M}$-convex. -/
theorem not_isMConvex_finTwo_quad_pure :
    ¬ IsMConvex ({Finsupp.single (0 : Fin 2) 2, Finsupp.single (1 : Fin 2) 2} :
      Set (Fin 2 →₀ ℕ)) := by
  intro h
  obtain ⟨j, hjlt, hjmem⟩ := h _ (Set.mem_insert _ _) _
    (Set.mem_insert_of_mem _ (Set.mem_singleton _)) 0 (by simp)
  have hj1 : j = 1 := by fin_cases j <;> [simp at hjlt; rfl]
  subst hj1; rcases hjmem with h_eq | h_eq <;> (have := Finsupp.ext_iff.mp h_eq 0; simp at this)
