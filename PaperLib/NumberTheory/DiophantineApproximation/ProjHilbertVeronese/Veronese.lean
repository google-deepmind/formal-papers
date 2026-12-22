module

public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Basic
public import PaperLib.NumberTheory.DiophantineApproximation.ProjHilbertVeronese.Hilbert

import Mathlib.RingTheory.GradedAlgebra.Radical

/-!
# Veronese Pushforward and Pullback Ideals

standard Lean axioms Veronese $K$-algebra homomorphism `MvPolynomial.veroneseHom`, pushforward
ideal
`MvPolynomial.veroneseIdeal`, and pullback homogeneous ideal `MvPolynomial.veronesePullbackIdeal`
on canonical `TauCeti.veroneseDim` and `TauCeti.veroneseMonomials`, together with degree-`d`
surjectivity, zero-locus compatibility, Hilbert function/degree rescaling, primality, and
relevance preservation.

## Main declarations

- **Veronese algebra homomorphism (`MvPolynomial`)**:
  `veroneseHom`, `veroneseHom_def`, `veroneseHom_X`, `veroneseHom_C`, `eval_veroneseMonomials_eq`,
  `isHomogeneous_veroneseMonomials_X`, `isHomogeneous_veroneseHom`,
  `veroneseHom_surjective_homogeneous`.
- **Veronese pushforward ideal (`MvPolynomial`)**:
  `veroneseIdeal`, `veroneseIdeal_def`, `mem_veroneseIdeal_iff`, `veroneseIdeal_top`,
  `isHomogeneous_veroneseIdeal`, `mem_idealZeroLocus_veroneseIdeal_iff`,
  `hilbertFunction_veroneseIdeal`, `hasHilbertDimDeg_veroneseIdeal`.
- **Veronese pullback ideal (`MvPolynomial`)**:
  `veronesePullbackIdeal`, `mem_veronesePullbackIdeal_iff`, `veronesePullbackIdeal_top`,
  `isHomogeneous_veronesePullbackIdeal`, `isPrime_of_homogeneous_mul_mem`,
  `veroneseHom_mem_pullback_iff`, `hilbertFunction_veronesePullbackIdeal`,
  `isPrime_veronesePullbackIdeal`, `ideal_le_veronesePullbackIdeal_iff`,
  `exists_X_notMem_veronesePullbackIdeal`.
-/

public section

open Filter Topology
open scoped LinearAlgebra.Projectivization

attribute [local instance] MvPolynomial.gradedAlgebra

namespace MvPolynomial

section VeroneseHom

/-- The degree-`d` Veronese $K$-algebra homomorphism
$K[Y_k : k < \mathrm{veroneseDim}(M, d)] \to K[X_0, \dots, X_{M - 1}]$ sending each coordinate
variable `X k` to the canonical degree-`d` monomial `TauCeti.veroneseMonomials d MvPolynomial.X k`.
-/
noncomputable def veroneseHom (K : Type*) [CommSemiring K] (M d : ℕ) :
    MvPolynomial (Fin (TauCeti.veroneseDim M d)) K →ₐ[K] MvPolynomial (Fin M) K :=
  MvPolynomial.aeval (TauCeti.veroneseMonomials d (MvPolynomial.X (R := K)))

/-- Unfolding equation for `MvPolynomial.veroneseHom`. -/
theorem veroneseHom_def (K : Type*) [CommSemiring K] (M d : ℕ) :
    veroneseHom K M d =
      MvPolynomial.aeval (TauCeti.veroneseMonomials d (MvPolynomial.X (R := K))) := by rfl

/-- Evaluation of `veroneseHom K M d` on a coordinate variable `X k` yields the `k`-th degree-`d`
Veronese monomial. -/
@[simp]
theorem veroneseHom_X (K : Type*) [CommSemiring K] (M d : ℕ)
    (k : Fin (TauCeti.veroneseDim M d)) :
    veroneseHom K M d (X k) = TauCeti.veroneseMonomials d (X (R := K)) k := by
  rw [veroneseHom_def, aeval_X]

/-- `veroneseHom K M d` fixes constant polynomials `C r`. -/
theorem veroneseHom_C (K : Type*) [CommSemiring K] (M d : ℕ) (r : K) :
    veroneseHom K M d (C r) = C r := by
  rw [veroneseHom_def, aeval_C, algebraMap_eq]

/-- Evaluating a polynomial `G` at `TauCeti.veroneseMonomials d x` equals evaluating
`veroneseHom K M d G` at `x`. -/
theorem eval_veroneseMonomials_eq {K : Type*} [CommSemiring K] {M d : ℕ}
    (x : Fin M → K) (G : MvPolynomial (Fin (TauCeti.veroneseDim M d)) K) :
    eval (TauCeti.veroneseMonomials d x) G = eval x (veroneseHom K M d G) := by
  induction G using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p k hp => simp [hp, TauCeti.veroneseMonomials_apply]

/-- Every canonical degree-`d` Veronese monomial in `X` is homogeneous of degree `d`. -/
theorem isHomogeneous_veroneseMonomials_X (K : Type*) [CommSemiring K] (M d : ℕ)
    (k : Fin (TauCeti.veroneseDim M d)) :
    (TauCeti.veroneseMonomials d (X (R := K)) k).IsHomogeneous d := by
  rw [TauCeti.veroneseMonomials_apply]
  have h := IsHomogeneous.prod Finset.univ
    (fun i : Fin M ↦ (X i : MvPolynomial (Fin M) K) ^ TauCeti.veroneseExponent M d k i)
    (fun i : Fin M ↦ TauCeti.veroneseExponent M d k i)
    fun i _ ↦ by simpa using (isHomogeneous_X K i).pow (TauCeti.veroneseExponent M d k i)
  rwa [TauCeti.sum_veroneseExponent] at h

/-- `veroneseHom K M d` maps degree-`t` homogeneous polynomials to degree-`d * t` homogeneous
polynomials. -/
theorem isHomogeneous_veroneseHom {K : Type*} [CommSemiring K] {M d t : ℕ}
    {G : MvPolynomial (Fin (TauCeti.veroneseDim M d)) K} (hG : G.IsHomogeneous t) :
    (veroneseHom K M d G).IsHomogeneous (d * t) := by
  rw [veroneseHom_def, aeval_def, algebraMap_eq]
  exact hG.eval₂ C (TauCeti.veroneseMonomials d X)
    (isHomogeneous_C _) (isHomogeneous_veroneseMonomials_X K M d)

/-- `veroneseHom K M d` maps `homogeneousSubmodule _ K t` surjectively onto
`homogeneousSubmodule (Fin M) K (d * t)`. -/
theorem veroneseHom_surjective_homogeneous (K : Type*) [CommSemiring K] (M d t : ℕ) :
    ∀ F ∈ homogeneousSubmodule (Fin M) K (d * t),
      ∃ G ∈ homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K t,
        veroneseHom K M d G = F := by
  have hdeg_d : ∀ F ∈ homogeneousSubmodule (Fin M) K d,
      ∃ G ∈ homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K 1,
        veroneseHom K M d G = F := by
    intro F hF
    induction hF using IsWeightedHomogeneous.induction_on with
    | zero => exact ⟨0, Submodule.zero_mem _, map_zero _⟩
    | add p₁ p₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨G₁, hG₁, rfl⟩; rcases ih₂ with ⟨G₂, hG₂, rfl⟩
      exact ⟨G₁ + G₂, Submodule.add_mem _ hG₁ hG₂, map_add _ _ _⟩
    | monomial s r hs =>
      have hsum : ∑ i : Fin M, s i = d := by
        rw [← Finsupp.sum_fintype s (fun _ n ↦ n) (fun _ ↦ rfl)]
        simpa [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul] using hs
      let k := (TauCeti.veroneseExponentEquiv M d).symm ⟨fun i ↦ s i, hsum⟩
      refine ⟨C r * X k, (mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_C_mul_X r k), ?_⟩
      rw [map_mul, veroneseHom_C, veroneseHom_X, TauCeti.veroneseMonomials_apply,
        TauCeti.veroneseExponent_veroneseExponentEquiv_symm]
      change C r * ∏ i : Fin M, (X i : MvPolynomial (Fin M) K) ^ s i = monomial s r
      rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  induction t with
  | zero =>
    intro F hF
    rw [Nat.mul_zero, homogeneousSubmodule_zero] at hF
    rcases Submodule.mem_one.mp hF with ⟨r, rfl⟩
    exact ⟨algebraMap K _ r,
      by rw [homogeneousSubmodule_zero]; exact Submodule.mem_one.mpr ⟨r, rfl⟩,
      AlgHom.commutes _ r⟩
  | succ t ih =>
    have hpow : homogeneousSubmodule (Fin M) K (d * (t + 1)) =
        homogeneousSubmodule (Fin M) K d * homogeneousSubmodule (Fin M) K (d * t) := by
      rw [← homogeneousSubmodule_one_pow (σ := Fin M) K (d * (t + 1)),
        ← homogeneousSubmodule_one_pow (σ := Fin M) K d,
        ← homogeneousSubmodule_one_pow (σ := Fin M) K (d * t),
        mul_add, mul_one, add_comm (d * t) d, pow_add]
    rw [hpow]
    intro F hF
    refine Submodule.mul_induction_on hF (fun a ha b hb ↦ ?_)
      (fun _ _ ⟨Gx, hGx, hx⟩ ⟨Gy, hGy, hy⟩ ↦
        ⟨Gx + Gy, Submodule.add_mem _ hGx hGy, by rw [map_add, hx, hy]⟩)
    rcases hdeg_d a ha with ⟨Ga, hGa, rfl⟩
    rcases ih b hb with ⟨Gb, hGb, rfl⟩
    refine ⟨Ga * Gb, ?_, map_mul (veroneseHom K M d) Ga Gb⟩
    rw [mem_homogeneousSubmodule] at hGa hGb ⊢
    simpa [add_comm] using hGa.mul hGb

end VeroneseHom

section VeroneseIdeal

/-- Ideal of the degree-`d` Veronese image of `V(I)` in `K[Y_k]`: the comap of `I` along
`veroneseHom K M d`. -/
noncomputable def veroneseIdeal {K : Type*} [CommSemiring K] {M : ℕ} (d : ℕ)
    (I : Ideal (MvPolynomial (Fin M) K)) :
    Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K) :=
  I.comap (veroneseHom K M d).toRingHom

/-- Unfolding equation for `MvPolynomial.veroneseIdeal`. -/
theorem veroneseIdeal_def {K : Type*} [CommSemiring K] {M : ℕ} (d : ℕ)
    (I : Ideal (MvPolynomial (Fin M) K)) :
    veroneseIdeal d I = I.comap (veroneseHom K M d).toRingHom := by rfl

/-- Membership in `veroneseIdeal d I`: `G ∈ veroneseIdeal d I` if and only if
`veroneseHom K M d G ∈ I`. -/
@[simp, grind =]
theorem mem_veroneseIdeal_iff {K : Type*} [CommSemiring K] {M d : ℕ}
    {I : Ideal (MvPolynomial (Fin M) K)}
    {G : MvPolynomial (Fin (TauCeti.veroneseDim M d)) K} :
    G ∈ veroneseIdeal d I ↔ veroneseHom K M d G ∈ I := by rfl

/-- The Veronese pushforward ideal of `⊤` is `⊤`. -/
@[simp]
theorem veroneseIdeal_top {K : Type*} [CommSemiring K] {M : ℕ} (d : ℕ) :
    veroneseIdeal d (⊤ : Ideal (MvPolynomial (Fin M) K)) = ⊤ := by rfl

variable {K : Type*} [Field K]

/-- `veroneseIdeal d I` is homogeneous whenever `I` is homogeneous and `1 ≤ d`. -/
theorem isHomogeneous_veroneseIdeal {M d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin M) K)) :
    (veroneseIdeal d I).IsHomogeneous (homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K) := by
  classical
  intro t G hG
  rw [mem_veroneseIdeal_iff] at hG ⊢
  have hproj : homogeneousComponent (d * t) (veroneseHom K M d G) ∈ I :=
    homogeneousComponent_mem_of_mem hI hG (d * t)
  have hsum : homogeneousComponent (d * t) (veroneseHom K M d G) =
      veroneseHom K M d
        (DirectSum.decompose (homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K) G t) := by
    conv_lhs =>
      rw [← DirectSum.sum_support_decompose
        (homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K) G]
    simp only [map_sum]
    rw [Finset.sum_eq_single t]
    · exact homogeneousComponent_eq_self (isHomogeneous_veroneseHom
        ((mem_homogeneousSubmodule t _).mp (Subtype.prop _)))
    · intro m _ hmt
      rw [homogeneousComponent_of_mem (isHomogeneous_veroneseHom
        ((mem_homogeneousSubmodule m _).mp (Subtype.prop _)))]
      split_ifs with hdtm
      · exact absurd (Nat.eq_of_mul_eq_mul_left (by omega) hdtm) hmt.symm
      · rfl
    · intro ht_not; simp [DFinsupp.notMem_support_iff.mp ht_not]
  rwa [hsum] at hproj

/-- Rational points of `veroneseIdeal d I` on the Veronese image match `idealZeroLocus I` for every
homogeneous ideal `I` and `1 ≤ d`. -/
theorem mem_idealZeroLocus_veroneseIdeal_iff {M d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    (p : ℙ K (Fin M → K)) :
    Projectivization.veronese K d p ∈ Projectivization.idealZeroLocus (veroneseIdeal d I) ↔
      p ∈ Projectivization.idealZeroLocus I := by
  classical
  induction p using Projectivization.ind with | h x hx => ?_
  rw [Projectivization.veronese_mk,
    Projectivization.mem_idealZeroLocus_mk_iff (isHomogeneous_veroneseIdeal hd hI),
    Projectivization.mem_idealZeroLocus_mk_iff hI]
  refine ⟨fun hv F hF ↦ ?_, fun hp G hG ↦ by rw [eval_veroneseMonomials_eq]; exact hp _ hG⟩
  rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin M) K) F, map_sum]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  set Fm : MvPolynomial (Fin M) K :=
    (DirectSum.decompose (homogeneousSubmodule (Fin M) K) F m : MvPolynomial (Fin M) K)
  have hpowH : (Fm ^ d).IsHomogeneous (d * m) := by
    simpa [mul_comm] using ((mem_homogeneousSubmodule m _).mp (Subtype.prop _)).pow d
  obtain ⟨Gm, -, hGm⟩ := veroneseHom_surjective_homogeneous K M d m (Fm ^ d)
    ((mem_homogeneousSubmodule (d * m) _).mpr hpowH)
  have hGm_mem : Gm ∈ veroneseIdeal d I := by
    rw [mem_veroneseIdeal_iff, hGm]; exact Ideal.pow_mem_of_mem I (hI m hF) d (by omega)
  have heval0 : (eval x Fm) ^ d = 0 := by
    rw [← map_pow, ← hGm, ← eval_veroneseMonomials_eq]; exact hv Gm hGm_mem
  exact (pow_eq_zero_iff (by omega)).mp heval0

private lemma hilbertFunction_eq_of_veroneseHom_mem_iff {M d t : ℕ}
    {I' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)}
    {J : Ideal (MvPolynomial (Fin M) K)}
    (hiff : ∀ G ∈ homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K t,
      veroneseHom K M d G ∈ J ↔ G ∈ I') :
    hilbertFunction I' t = hilbertFunction J (d * t) := by
  let φt : homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K t →ₗ[K]
      GradedQuotient J (d * t) :=
    { toFun := fun g ↦ mkGradedQuotient J (d * t)
        ⟨veroneseHom K M d g.val,
          (mem_homogeneousSubmodule (d * t) _).mpr
            (isHomogeneous_veroneseHom ((mem_homogeneousSubmodule t _).mp g.property))⟩
      map_add' := fun _ _ ↦ by rw [← map_add]; congr 1; ext; simp
      map_smul' := fun _ _ ↦ by rw [RingHom.id_apply, ← map_smul]; congr 1; ext; simp }
  have hsurj : Function.Surjective φt := fun y ↦ by
    obtain ⟨f, rfl⟩ := mkGradedQuotient_surjective J (d * t) y
    obtain ⟨G, hG, hEq⟩ := veroneseHom_surjective_homogeneous K M d t f.val f.property
    exact ⟨⟨G, hG⟩, by simp [φt, hEq]⟩
  have hker : LinearMap.ker φt = idealHomogeneousSubmodule I' t := by
    ext ⟨G, hG⟩
    simp only [LinearMap.mem_ker, φt, LinearMap.coe_mk, AddHom.coe_mk,
      mkGradedQuotient_eq_zero_iff, mem_idealHomogeneousSubmodule_iff]
    exact hiff G hG
  simpa only [hilbertFunction_def] using
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans (φt.quotKerEquivOfSurjective hsurj)).finrank_eq

/-- Hilbert function identity $H_{S' / \mathrm{veroneseIdeal}(d, I)}(t) = H_{S / I}(d t)$. -/
@[simp]
theorem hilbertFunction_veroneseIdeal {M : ℕ} (d t : ℕ)
    (I : Ideal (MvPolynomial (Fin M) K)) :
    hilbertFunction (veroneseIdeal d I) t = hilbertFunction I (d * t) :=
  hilbertFunction_eq_of_veroneseHom_mem_iff fun _ _ ↦ Iff.rfl

/-- Degree rescaling $d^m \cdot \mathrm{deg}$ of `HasHilbertDimDeg` under `veroneseIdeal` for
`1 ≤ d`. -/
theorem hasHilbertDimDeg_veroneseIdeal {M d m deg : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin M) K)} (hI : HasHilbertDimDeg I m deg) :
    HasHilbertDimDeg (veroneseIdeal d I) m (d ^ m * deg) := by
  have hd_pos : 0 < d := by omega
  refine (hasHilbertDimDeg_iff _ _ _).mpr ⟨Nat.mul_pos (Nat.pow_pos hd_pos) hI.one_le_deg, ?_⟩
  have hmul_top : Tendsto (fun t : ℕ ↦ d * t) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ Nat.mul_le_mul_left d h)
      fun b ↦ ⟨b, Nat.le_mul_of_pos_left b hd_pos⟩
  have hsub := (hI.tendsto.comp hmul_top).const_mul ((d : ℝ) ^ m)
  have hev : (fun t : ℕ ↦ (d : ℝ) ^ m *
        ((hilbertFunction I (d * t) : ℝ) * (m.factorial : ℝ) /
          ((d * t : ℕ) : ℝ) ^ m)) =ᶠ[atTop]
      (fun t : ℕ ↦ (hilbertFunction (veroneseIdeal d I) t : ℝ) *
        (m.factorial : ℝ) / (t : ℝ) ^ m) := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    have hd_ne : (d : ℝ) ≠ 0 := by positivity
    rw [hilbertFunction_veroneseIdeal, Nat.cast_mul, mul_pow]
    field_simp [pow_ne_zero m hd_ne]
  exact (show ((d : ℝ) ^ m * (deg : ℝ)) = ((d ^ m * deg : ℕ) : ℝ) by push_cast; rfl) ▸
    (hsub.congr' hev)

end VeroneseIdeal

section VeronesePullbackIdeal

private lemma coe_decompose_eq_homogeneousComponent {σ R : Type*} [CommSemiring R]
    (F : MvPolynomial σ R) (m : ℕ) :
    (DirectSum.decompose (homogeneousSubmodule σ R) F m : MvPolynomial σ R) =
      homogeneousComponent m F := by
  rw [← DirectSum.Decomposition.decompose'_eq]
  exact MvPolynomial.decomposition.decompose'_apply F m

private lemma mul_mem_homogeneousSubmodule_of_eq {σ R : Type*} [CommRing R] {a b c : ℕ}
    {p q : MvPolynomial σ R} (hp : p ∈ homogeneousSubmodule σ R a)
    (hq : q ∈ homogeneousSubmodule σ R b) (hab : a + b = c) :
    p * q ∈ homogeneousSubmodule σ R c := by
  rw [mem_homogeneousSubmodule, ← hab]
  exact ((mem_homogeneousSubmodule a p).mp hp).mul ((mem_homogeneousSubmodule b q).mp hq)

/-- Pullback homogeneous ideal in $K[X_0, \dots, X_{M - 1}]$ associated to an ideal $P'$ of the
degree-`d` Veronese coordinate ring $K[Y_k]$. -/
noncomputable def veronesePullbackIdeal {K : Type*} [CommRing K] {M : ℕ} (d : ℕ)
    (P' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)) :
    Ideal (MvPolynomial (Fin M) K) where
  carrier := {F | ∀ (m t : ℕ), m ≤ d * t →
    ∀ H ∈ homogeneousSubmodule (Fin M) K (d * t - m),
      homogeneousComponent m F * H ∈ veroneseHom K M d '' P'}
  zero_mem' _ _ _ _ _ := ⟨0, P'.zero_mem, by simp⟩
  add_mem' {F₁ F₂} h₁ h₂ m t hmt H hH := by
    rcases h₁ m t hmt H hH with ⟨G₁, hG₁, hEq₁⟩
    rcases h₂ m t hmt H hH with ⟨G₂, hG₂, hEq₂⟩
    exact ⟨G₁ + G₂, P'.add_mem hG₁ hG₂,
      by rw [map_add, map_add, add_mul, hEq₁, hEq₂]⟩
  smul_mem' c F hF := by
    rw [smul_eq_mul]
    induction c using DirectSum.Decomposition.inductionOn (homogeneousSubmodule (Fin M) K) with
    | zero => exact fun _ _ _ _ _ ↦ ⟨0, P'.zero_mem, by simp⟩
    | add x y ihx ihy =>
      intro m t hmt H hH
      rw [add_mul, map_add, add_mul]
      rcases ihx m t hmt H hH with ⟨Gx, hGx, hEqx⟩
      rcases ihy m t hmt H hH with ⟨Gy, hGy, hEqy⟩
      exact ⟨Gx + Gy, P'.add_mem hGx hGy, by rw [map_add, hEqx, hEqy]⟩
    | homogeneous x =>
      rcases x with ⟨c, hc⟩; rename_i k
      intro m t hmt H hH
      rw [mul_comm c F, ((mem_homogeneousSubmodule k c).mp hc).homogeneousComponent_mul_right F m]
      split_ifs with hkm
      · have hch := mul_mem_homogeneousSubmodule_of_eq hc hH
          (by omega : k + (d * t - m) = d * t - (m - k))
        rcases hF (m - k) t (by omega) (c * H) hch with ⟨G, hG, hEq⟩
        exact ⟨G, hG, by rw [hEq]; ring⟩
      · exact ⟨0, P'.zero_mem, by simp⟩

/-- Membership in `veronesePullbackIdeal d P'`: every homogeneous component `F_m` satisfies
`F_m * H ∈ veroneseHom K M d '' P'` for every `m ≤ d * t` and `H` of degree `d * t - m`. -/
@[grind =]
theorem mem_veronesePullbackIdeal_iff {K : Type*} [CommRing K] {M d : ℕ}
    {P' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)}
    {F : MvPolynomial (Fin M) K} :
    F ∈ veronesePullbackIdeal d P' ↔
      ∀ (m t : ℕ), m ≤ d * t →
        ∀ H ∈ homogeneousSubmodule (Fin M) K (d * t - m),
          homogeneousComponent m F * H ∈ veroneseHom K M d '' P' := by rfl

/-- The Veronese pullback ideal of `⊤` is `⊤`. -/
@[simp]
theorem veronesePullbackIdeal_top {K : Type*} [CommRing K] {M : ℕ} (d : ℕ) :
    veronesePullbackIdeal d
      (⊤ : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)) = ⊤ := by
  rw [Ideal.eq_top_iff_one]
  intro m t hmt H hH
  have h1H := mul_mem_homogeneousSubmodule_of_eq
    (homogeneousComponent_mem m (1 : MvPolynomial (Fin M) K)) hH (Nat.add_sub_of_le hmt)
  obtain ⟨G, -, hG⟩ := veroneseHom_surjective_homogeneous K M d t _ h1H
  exact ⟨G, Submodule.mem_top, hG⟩

/-- `veronesePullbackIdeal d P'` is always a homogeneous ideal. -/
theorem isHomogeneous_veronesePullbackIdeal {K : Type*} [CommRing K] {M : ℕ} (d : ℕ)
    (P' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)) :
    (veronesePullbackIdeal d P').IsHomogeneous (homogeneousSubmodule (Fin M) K) := by
  intro k F hF m t hmt H hH
  rw [coe_decompose_eq_homogeneousComponent,
    homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous k F)]
  split_ifs with hmk
  · subst hmk; exact hF m t hmt H hH
  · exact ⟨0, P'.zero_mem, by simp⟩

/-- Primality of a homogeneous ideal in `MvPolynomial σ K` from primality on homogeneous
elements. -/
theorem isPrime_of_homogeneous_mul_mem {K σ : Type*} [CommRing K]
    {I : Ideal (MvPolynomial σ K)} (hHom : I.IsHomogeneous (homogeneousSubmodule σ K))
    (hne : I ≠ ⊤)
    (hprime_hom : ∀ {a b : ℕ} {A B : MvPolynomial σ K},
      A ∈ homogeneousSubmodule σ K a → B ∈ homogeneousSubmodule σ K b →
        A * B ∈ I → A ∈ I ∨ B ∈ I) :
    I.IsPrime :=
  hHom.isPrime_of_homogeneous_mem_or_mem hne fun ⟨_, hA⟩ ⟨_, hB⟩ hAB ↦
    hprime_hom hA hB hAB

variable {K : Type*} [Field K]

/-- For homogeneous `G` of degree `s` and `veroneseIdeal d ⊥ ≤ P'`,
`veroneseHom K M d G ∈ veronesePullbackIdeal d P' ↔ G ∈ P'`. -/
theorem veroneseHom_mem_pullback_iff {M d s : ℕ}
    {P' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)}
    (hker : veroneseIdeal d (⊥ : Ideal (MvPolynomial (Fin M) K)) ≤ P')
    {G : MvPolynomial (Fin (TauCeti.veroneseDim M d)) K}
    (hG : G ∈ homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K s) :
    veroneseHom K M d G ∈ veronesePullbackIdeal d P' ↔ G ∈ P' := by
  have hGs : (veroneseHom K M d G).IsHomogeneous (d * s) :=
    isHomogeneous_veroneseHom ((mem_homogeneousSubmodule s _).mp hG)
  constructor
  · intro hmem
    have h1 : homogeneousComponent (d * s) (veroneseHom K M d G) * 1 ∈
        veroneseHom K M d '' P' :=
      hmem (d * s) s le_rfl 1 (by
        rw [Nat.sub_self, homogeneousSubmodule_zero]
        exact Submodule.mem_one.mpr ⟨1, map_one _⟩)
    rw [homogeneousComponent_eq_self hGs, mul_one] at h1
    rcases h1 with ⟨G', hG', hEq⟩
    have hdiff : G - G' ∈ veroneseIdeal d (⊥ : Ideal (MvPolynomial (Fin M) K)) := by
      rw [mem_veroneseIdeal_iff, Ideal.mem_bot, map_sub, hEq, sub_self]
    simpa using P'.add_mem hG' (hker hdiff)
  · intro hGP' m t hmt H hH
    rw [homogeneousComponent_of_mem hGs]
    split_ifs with hmds
    · subst hmds
      rw [← Nat.mul_sub_left_distrib d t s] at hH
      obtain ⟨GH, -, hGH⟩ := veroneseHom_surjective_homogeneous K M d (t - s) H hH
      exact ⟨G * GH, P'.mul_mem_right GH hGP', by rw [map_mul, hGH]⟩
    · exact ⟨0, P'.zero_mem, by simp⟩

/-- Hilbert function identity $H_{S' / P'}(t) = H_{S / \mathrm{veronesePullbackIdeal}(d, P')}(d t)$
whenever `veroneseIdeal d ⊥ ≤ P'`. -/
theorem hilbertFunction_veronesePullbackIdeal {M d t : ℕ}
    {P' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)}
    (hker : veroneseIdeal d (⊥ : Ideal (MvPolynomial (Fin M) K)) ≤ P') :
    hilbertFunction P' t = hilbertFunction (veronesePullbackIdeal d P') (d * t) :=
  hilbertFunction_eq_of_veroneseHom_mem_iff fun _ hG ↦
    veroneseHom_mem_pullback_iff hker hG

/-- Primality of `veronesePullbackIdeal d P'` when `P'` is prime and contains
`veroneseIdeal d ⊥`. -/
theorem isPrime_veronesePullbackIdeal {M d : ℕ}
    {P' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)}
    (hP' : P'.IsPrime) (hker : veroneseIdeal d (⊥ : Ideal (MvPolynomial (Fin M) K)) ≤ P') :
    (veronesePullbackIdeal d P').IsPrime := by
  refine isPrime_of_homogeneous_mul_mem (isHomogeneous_veronesePullbackIdeal d P') ?_ ?_
  · intro htop
    have h1_hom : (1 : MvPolynomial (Fin (TauCeti.veroneseDim M d)) K) ∈
        homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K 0 := by
      rw [homogeneousSubmodule_zero]; exact Submodule.mem_one.mpr ⟨1, map_one _⟩
    have h1_mem : (1 : MvPolynomial (Fin M) K) ∈ veronesePullbackIdeal d P' :=
      htop ▸ Submodule.mem_top
    have h1P' : (1 : MvPolynomial (Fin (TauCeti.veroneseDim M d)) K) ∈ P' :=
      (veroneseHom_mem_pullback_iff hker h1_hom).mp (by simpa using h1_mem)
    exact hP'.ne_top (Ideal.eq_top_of_isUnit_mem P' h1P' isUnit_one)
  · intro a b A B hA hB hAB
    by_contra hnot; push Not at hnot; rcases hnot with ⟨hAI, hBI⟩
    have hex_witness : ∀ {k : ℕ} {D : MvPolynomial (Fin M) K},
        D ∈ homogeneousSubmodule (Fin M) K k → D ∉ veronesePullbackIdeal d P' →
        ∃ (t : ℕ) (G : MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)
          (H : MvPolynomial (Fin M) K),
          k ≤ d * t ∧ H ∈ homogeneousSubmodule (Fin M) K (d * t - k) ∧
            veroneseHom K M d G = D * H ∧ G ∉ P' := by
      intro k D hD hDI
      by_contra hall; push Not at hall
      apply hDI; intro m t hmt H hH
      rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule k D).mp hD)]
      split_ifs with hmk
      · subst hmk
        obtain ⟨G, -, hG⟩ := veroneseHom_surjective_homogeneous K M d t (D * H)
          (mul_mem_homogeneousSubmodule_of_eq hD hH (Nat.add_sub_of_le hmt))
        exact ⟨G, hall t G H hmt hH hG, hG⟩
      · exact ⟨0, P'.zero_mem, by simp⟩
    obtain ⟨t₁, G₁, H₁, ht₁, hH₁, hEq₁, hG₁⟩ := hex_witness hA hAI
    obtain ⟨t₂, G₂, H₂, ht₂, hH₂, hEq₂, hG₂⟩ := hex_witness hB hBI
    have hH₁₂ := mul_mem_homogeneousSubmodule_of_eq hH₁ hH₂
      (by rw [Nat.mul_add]; omega : (d * t₁ - a) + (d * t₂ - b) = d * (t₁ + t₂) - (a + b))
    have hmem_im := hAB (a + b) (t₁ + t₂) (by rw [Nat.mul_add]; omega) (H₁ * H₂) hH₁₂
    rw [homogeneousComponent_eq_self
      (((mem_homogeneousSubmodule a A).mp hA).mul ((mem_homogeneousSubmodule b B).mp hB))]
      at hmem_im
    rcases hmem_im with ⟨G', hG', hEq'⟩
    have hdiff : G₁ * G₂ - G' ∈ veroneseIdeal d (⊥ : Ideal (MvPolynomial (Fin M) K)) := by
      rw [mem_veroneseIdeal_iff, Ideal.mem_bot, map_sub, map_mul, hEq₁, hEq₂, hEq']; ring
    have hprod_mem : G₁ * G₂ ∈ P' := by simpa using P'.add_mem hG' (hker hdiff)
    rcases hP'.mem_or_mem hprod_mem with h1 | h2
    · exact hG₁ h1
    · exact hG₂ h2

/-- Inclusion equivalence `I ≤ veronesePullbackIdeal d P' ↔ veroneseIdeal d I ≤ P'` for
homogeneous ideals `I` when `P'` is prime, contains `veroneseIdeal d ⊥`, and `1 ≤ d`. -/
theorem ideal_le_veronesePullbackIdeal_iff {M d : ℕ} (hd : 1 ≤ d)
    {I : Ideal (MvPolynomial (Fin M) K)}
    (hI : I.IsHomogeneous (homogeneousSubmodule (Fin M) K))
    {P' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)}
    (hP' : P'.IsPrime) (hker : veroneseIdeal d (⊥ : Ideal (MvPolynomial (Fin M) K)) ≤ P') :
    I ≤ veronesePullbackIdeal d P' ↔ veroneseIdeal d I ≤ P' := by
  classical
  refine ⟨fun hle G hG ↦ ?_, fun hle F hF ↦ ?_⟩
  · rw [← DirectSum.sum_support_decompose
      (homogeneousSubmodule (Fin (TauCeti.veroneseDim M d)) K) G]
    exact Ideal.sum_mem P' fun t _ ↦
      (veroneseHom_mem_pullback_iff hker (Subtype.prop _)).mp
        (hle (isHomogeneous_veroneseIdeal hd hI t hG))
  · rw [← DirectSum.sum_support_decompose (homogeneousSubmodule (Fin M) K) F]
    refine Ideal.sum_mem (veronesePullbackIdeal d P') fun m _ ↦ ?_
    set Fm : MvPolynomial (Fin M) K :=
      (DirectSum.decompose (homogeneousSubmodule (Fin M) K) F m : MvPolynomial (Fin M) K)
    have hpow_hom : Fm ^ d ∈ homogeneousSubmodule (Fin M) K (d * m) := by
      rw [mem_homogeneousSubmodule]
      simpa [mul_comm] using ((mem_homogeneousSubmodule m _).mp (Subtype.prop _)).pow d
    obtain ⟨Gm, hGm_hom, hGm_eq⟩ := veroneseHom_surjective_homogeneous K M d m (Fm ^ d) hpow_hom
    have hGm_P' : Gm ∈ P' := hle (by
      rw [mem_veroneseIdeal_iff, hGm_eq]; exact Ideal.pow_mem_of_mem I (hI m hF) d (by omega))
    exact (isPrime_veronesePullbackIdeal hP' hker).mem_of_pow_mem d
      (hGm_eq ▸ (veroneseHom_mem_pullback_iff hker hGm_hom).mpr hGm_P')

/-- Relevance preservation: if `P' ≥ veroneseIdeal d ⊥` omits some coordinate variable `X k`,
then `veronesePullbackIdeal d P'` omits some coordinate variable `X i` (`1 ≤ d`). -/
theorem exists_X_notMem_veronesePullbackIdeal {M d : ℕ} (hd : 1 ≤ d)
    {P' : Ideal (MvPolynomial (Fin (TauCeti.veroneseDim M d)) K)}
    (hker : veroneseIdeal d (⊥ : Ideal (MvPolynomial (Fin M) K)) ≤ P')
    (hrel : ∃ k : Fin (TauCeti.veroneseDim M d), X k ∉ P') :
    ∃ i : Fin M, X i ∉ veronesePullbackIdeal d P' := by
  classical
  rcases hrel with ⟨k, hk⟩
  by_contra hall; push Not at hall; apply hk
  refine (veroneseHom_mem_pullback_iff hker
    ((mem_homogeneousSubmodule 1 _).mpr (isHomogeneous_X K k))).mp ?_
  have hsum := TauCeti.sum_veroneseExponent (N := M) d k
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin M, 0 < TauCeti.veroneseExponent M d k i₀ := by
    by_contra h0; push Not at h0
    have hzero : ∑ i : Fin M, TauCeti.veroneseExponent M d k i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.le_zero.mp (h0 i)
    omega
  rw [veroneseHom_X, TauCeti.veroneseMonomials_apply,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
    show (X i₀ : MvPolynomial (Fin M) K) ^ TauCeti.veroneseExponent M d k i₀ =
      X i₀ * X i₀ ^ (TauCeti.veroneseExponent M d k i₀ - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hi₀], mul_assoc]
  exact (veronesePullbackIdeal d P').mul_mem_right _ (hall i₀)

end VeronesePullbackIdeal

end MvPolynomial
