module

public import Mathlib.FieldTheory.RatFunc.Valuation

/-!
# Projective Lattice Pairs and Twisted Global Sections over Rational Function Fields

Projective lattice pairs $(L^+, L^-)$ in vector spaces $V$ over $F(X)$, consisting of an
$F[X]$-submodule $L^+$ at finite places and an $\mathcal{O}_\infty$-submodule $L^-$ at infinity,
together with twisted global section spaces $H^0(L, m)$, diagonal models $\mathcal{O}_b(k)$, free
local lattice bases, and finiteness and vanishing of $H^0(L, m)$.

## Main declarations

- `RatFunc.instAlgebraFieldInftyValuationSubring`,
  `RatFunc.exists_eq_polynomial_add_X_inv_mul_inftyValuationSubring`: $F$-algebra structure on
  $\mathcal{O}_\infty$ and Euclidean decomposition $F(X) = F[X] + X^{-1}\mathcal{O}_\infty$.
- `RatFunc.ProjectiveLatticePair`, `RatFunc.ProjectiveLatticePair.IsFullLattice`,
  `RatFunc.ProjectiveLatticePair.ofBasis`, `RatFunc.ProjectiveLatticePair.trivial`: projective
  lattice pairs, full-rank predicate, and diagonal and trivial model pairs.
- `RatFunc.ProjectiveLatticePair.globalSection`, `RatFunc.ProjectiveLatticePair.map`,
  `RatFunc.ProjectiveLatticePair.twist`, `RatFunc.ProjectiveLatticePair.scalePos`,
  `RatFunc.ProjectiveLatticePair.scaleNeg`: twisted global sections $H^0(L, m)$ and functorial,
  twisting, and scalar transformations.
- `RatFunc.ProjectiveLatticePair.ofBasisGlobalSectionEquiv`,
  `RatFunc.ProjectiveLatticePair.finrank_globalSection_ofBasis`,
  `RatFunc.ProjectiveLatticePair.finrank_globalSection_trivial`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.exists_basis_pos`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.exists_basis_neg`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.exists_ofBasis_le_and_le`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.finiteDimensional_globalSection`,
  `RatFunc.ProjectiveLatticePair.IsFullLattice.exists_globalSection_eq_bot`: diagonal section
  isomorphism and dimension formulas, free local bases, constant-slope diagonal bounds, and
  finiteness and vanishing of $H^0(L, m)$.

## References

* Ernst-Ulrich Gekeler, *Modular forms for \(\mathrm{GL}(r, \mathbb{F}_{q}[T])\): Hecke
  operators and growth of expansion coefficients*, arXiv:2511.01712 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

section IntDegreeHelpers

open WithZero

variable {F : Type*} [Field F]

private lemma RatFunc.intDegree_X_zpow (k : ℤ) :
    ((RatFunc.X : RatFunc F) ^ k).intDegree = k := by
  classical
  have hval := RatFunc.inftyValuation.X_zpow F k
  rw [RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_ne_zero F (zpow_ne_zero k (RatFunc.X_ne_zero (K := F)))] at hval
  exact WithZero.exp_injective hval

private lemma RatFunc.mem_inftySubring_iff [DecidableEq (RatFunc F)] (r : RatFunc F) :
    r ∈ (RatFunc.inftyValuation F).valuationSubring ↔ r.intDegree ≤ 0 := by
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply]
  rcases eq_or_ne r 0 with rfl | hr
  · simp [RatFunc.inftyValuationDef]
  · rw [RatFunc.inftyValuation_of_ne_zero F hr, ← exp_zero, exp_le_exp]

end IntDegreeHelpers

section InftyValuationSubringAlgebra

open scoped Polynomial
open WithZero

variable {F : Type*} [Field F] [DecidableEq (RatFunc F)]

namespace RatFunc

/-- Canonical $F$-algebra structure on $\mathcal{O}_\infty \subseteq F(X)$ induced by constants. -/
noncomputable instance instAlgebraFieldInftyValuationSubring :
    Algebra F (inftyValuation F).valuationSubring :=
  ((algebraMap F (RatFunc F)).codRestrict (inftyValuation F).valuationSubring fun c ↦
    Valuation.IsTrivialOn.valuation_algebraMap_le_one (inftyValuation F) c).toAlgebra

/-- Coercing the image of $c \in F$ in $\mathcal{O}_\infty$ back to $F(X)$ yields $C(c)$. -/
@[simp, grind =]
lemma coe_algebraMap_inftyValuationSubring (c : F) :
    ((algebraMap F (inftyValuation F).valuationSubring c :
      (inftyValuation F).valuationSubring) : RatFunc F) = RatFunc.C c := rfl

/-- Scalar tower compatibility between $F$, $\mathcal{O}_\infty$, and any $F(X)$-module $V$. -/
instance instIsScalarTowerFieldInftyValuationSubring {V : Type*} [AddCommGroup V] [Module F V]
    [Module (RatFunc F) V] [IsScalarTower F (RatFunc F) V] :
    IsScalarTower F (inftyValuation F).valuationSubring V where
  smul_assoc c r v := by
    have hcr : ((c • r : (inftyValuation F).valuationSubring) : RatFunc F) =
        algebraMap F (RatFunc F) c * (r : RatFunc F) := rfl
    calc (c • r) • v = ((c • r : (inftyValuation F).valuationSubring) : RatFunc F) • v := rfl
      _ = c • ((r : RatFunc F) • v) := by rw [hcr, mul_smul, algebraMap_smul]

private lemma inftyValuationSubring_smul_def {V : Type*} [AddCommGroup V] [Module (RatFunc F) V]
    (c : (inftyValuation F).valuationSubring) (v : V) : c • v = (c : RatFunc F) • v := rfl

/-- Scalar multiplication by $c \in \mathcal{O}_\infty$ then $s \in F(X)$ equals scalar
multiplication by $(c : F(X)) \cdot s$. -/
lemma smul_inftyValuationSubring_smul {V : Type*} [AddCommGroup V] [Module (RatFunc F) V]
    (c : (inftyValuation F).valuationSubring) (s : RatFunc F) (v : V) :
    c • (s • v) = ((c : RatFunc F) * s) • v :=
  (inftyValuationSubring_smul_def c (s • v)).trans (mul_smul (c : RatFunc F) s v).symm

/-- Compatibility of $\mathcal{O}_\infty$-scalar multiplication with $F(X)$-linear maps. -/
instance instCompatibleSMulInftyValuationSubring {V W : Type*} [AddCommGroup V]
    [Module (RatFunc F) V] [AddCommGroup W] [Module (RatFunc F) W] :
    LinearMap.CompatibleSMul V W (inftyValuation F).valuationSubring (RatFunc F) where
  map_smul f r v := f.map_smul (r : RatFunc F) v

/-- Nonpositive integer powers $X^k$ ($k \le 0$) belong to $\mathcal{O}_\infty$. -/
lemma X_zpow_mem_inftyValuationSubring_of_nonpos {k : ℤ} (hk : k ≤ 0) :
    (RatFunc.X : RatFunc F) ^ k ∈ (inftyValuation F).valuationSubring := by
  rwa [Valuation.mem_valuationSubring_iff, inftyValuation.X_zpow, ← exp_zero, exp_le_exp]

private lemma isUnit_inftySubring_of_intDegree_eq_zero {r : RatFunc F} (hr : r ≠ 0)
    (hd : r.intDegree = 0) :
    ∃ u : (inftyValuation F).valuationSubringˣ,
      ((u : (inftyValuation F).valuationSubring) : RatFunc F) = r :=
  ⟨⟨⟨r, by rw [mem_inftySubring_iff, hd]⟩, ⟨r⁻¹, by rw [mem_inftySubring_iff, intDegree_inv, hd,
    neg_zero]⟩, Subtype.ext (mul_inv_cancel₀ hr), Subtype.ext (inv_mul_cancel₀ hr)⟩, rfl⟩

/-- Euclidean decomposition $F(X) = F[X] + X^{-1}\mathcal{O}_\infty$: every $f \in F(X)$ decomposes
as $p + X^{-1} t$ with $p \in F[X]$ and $t \in \mathcal{O}_\infty$. -/
theorem exists_eq_polynomial_add_X_inv_mul_inftyValuationSubring (f : RatFunc F) :
    ∃ (p : F[X]) (t : (inftyValuation F).valuationSubring),
      f = algebraMap F[X] (RatFunc F) p + (RatFunc.X : RatFunc F)⁻¹ * (t : RatFunc F) := by
  let q := f.denom
  have hq_rf : algebraMap F[X] (RatFunc F) q ≠ 0 := RatFunc.algebraMap_ne_zero f.denom_ne_zero
  let rem := f.num %ₘ q
  let t0 : RatFunc F :=
    (RatFunc.X : RatFunc F) * (algebraMap F[X] (RatFunc F) rem / algebraMap F[X] (RatFunc F) q)
  have ht0 : t0 ∈ (inftyValuation F).valuationSubring := by
    rw [mem_inftySubring_iff]
    rcases eq_or_ne rem 0 with hrem | hrem
    · simp [t0, hrem]
    · have hdeg : rem.natDegree < q.natDegree :=
        Polynomial.natDegree_lt_natDegree hrem (Polynomial.degree_modByMonic_lt f.num f.monic_denom)
      have hrem_rf : algebraMap F[X] (RatFunc F) rem ≠ 0 := RatFunc.algebraMap_ne_zero hrem
      rw [intDegree_mul (RatFunc.X_ne_zero (K := F)) (div_ne_zero hrem_rf hq_rf), intDegree_X,
        intDegree_div hrem_rf hq_rf, intDegree_polynomial, intDegree_polynomial]
      omega
  refine ⟨f.num /ₘ q, ⟨t0, ht0⟩, ?_⟩
  calc f = algebraMap F[X] (RatFunc F) (rem + q * (f.num /ₘ q)) / algebraMap F[X] (RatFunc F) q :=
          by rw [Polynomial.modByMonic_add_div f.num q, RatFunc.num_div_denom]
    _ = algebraMap F[X] (RatFunc F) (f.num /ₘ q) + (RatFunc.X : RatFunc F)⁻¹ * t0 := by
          rw [map_add, map_mul, add_div, mul_div_cancel_left₀ _ hq_rf, add_comm,
            inv_mul_cancel_left₀ (RatFunc.X_ne_zero (K := F))]

end RatFunc

end InftyValuationSubringAlgebra

section ModuleHelpers

/-- Evaluating `b.repr` on a `Fintype` linear combination recovers the coefficient function. -/
lemma Module.Basis.repr_finset_sum_smul {R V ι : Type*} [Semiring R] [AddCommMonoid V]
    [Module R V] [Fintype ι] (b : Module.Basis ι R V) (f : ι → R) (i : ι) :
    b.repr (∑ j : ι, f j • b j) i = f i := by rw [b.repr_sum_self]

private lemma exists_basis_span_eq_of_fg_of_span_eq_top {F V R : Type*} [Field F]
    [AddCommGroup V] [Module (RatFunc F) V] [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [Algebra R (RatFunc F)] [IsFractionRing R (RatFunc F)] [Module R V]
    [IsScalarTower R (RatFunc F) V] {M : Submodule R V} (hfg : M.FG)
    (hspan : Submodule.span (RatFunc F) (M : Set V) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank (RatFunc F) V)) (RatFunc F) V,
      Submodule.span R (Set.range b) = M := by
  have hfin : Module.Finite R M := Module.Finite.iff_fg.mpr hfg
  have htf : Module.IsTorsionFree R V := ⟨fun {r} hr v₁ v₂ hv ↦ by
    have hrv : (algebraMap R (RatFunc F) r) • (v₁ - v₂) = 0 := by
      rwa [IsScalarTower.algebraMap_smul, smul_sub, sub_eq_zero]
    have hr0 : algebraMap R (RatFunc F) r ≠ 0 := fun h0 ↦
      IsRegular.ne_zero hr (IsFractionRing.injective R (RatFunc F) (h0.trans (map_zero _).symm))
    exact sub_eq_zero.mp ((smul_eq_zero.mp hrv).resolve_left hr0)⟩
  have hfree : Module.Free R M := Module.free_of_finite_type_torsion_free'
  let bM := Module.Free.chooseBasis R M
  have hli : LinearIndependent (RatFunc F) (fun i ↦ (bM i : V)) :=
    (bM.linearIndependent.map' M.subtype (Submodule.ker_subtype M)).localization
      (RatFunc F) (nonZeroDivisors R)
  have hspan_M : Submodule.span R (Set.range fun i ↦ (bM i : V)) = M := by
    have hrg : (Set.range fun i ↦ (bM i : V)) = M.subtype '' Set.range bM := by ext; simp
    rw [hrg, ← Submodule.map_span, bM.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hspan_rf : Submodule.span (RatFunc F) (Set.range fun i ↦ (bM i : V)) = ⊤ := by
    rw [← Submodule.span_span_of_tower R, hspan_M, hspan]
  let bV := Module.Basis.mk hli hspan_rf.ge
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis bV).symm
  refine ⟨bV.reindex e, ?_⟩
  have hrange : Set.range (bV.reindex e) = Set.range (fun i ↦ (bM i : V)) := by
    ext x; simp only [Module.Basis.coe_reindex, Set.mem_range, Function.comp_apply, bV,
      Module.Basis.coe_mk]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩, fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩⟩
  rw [hrange, hspan_M]

private lemma span_map_restrictScalars_eq_top {K R V W : Type*} [Field K] [Semiring R]
    [AddCommMonoid V] [Module R V] [Module K V] [AddCommMonoid W] [Module R W] [Module K W]
    [LinearMap.CompatibleSMul V W R K] (f : V ≃ₗ[K] W) {M : Submodule R V}
    (hM : Submodule.span K (M : Set V) = ⊤) :
    Submodule.span K (M.map (f.toLinearMap.restrictScalars R) : Set W) = ⊤ := by
  have hcoe : (M.map (f.toLinearMap.restrictScalars R) : Set W) = f.toLinearMap '' (M : Set V) := by
    ext; simp
  rw [hcoe, ← Submodule.map_span, hM, Submodule.map_top, LinearEquiv.range]

private lemma finiteDimensional_degreeLT {F : Type*} [Field F] (n : ℕ) :
    FiniteDimensional F (Polynomial.degreeLT F n) :=
  FiniteDimensional.of_injective (Polynomial.degreeLTEquiv F n).toLinearMap
    (Polynomial.degreeLTEquiv F n).injective

private lemma mem_map_unit_smul_iff {R F V : Type*} [Field F] [Semiring R]
    [AddCommGroup V] [Module R V] [Module F V] [LinearMap.CompatibleSMul V V R F]
    (M : Submodule R V) (u : Fˣ) (v : V) :
    v ∈ M.map ((DistribMulAction.toLinearEquiv F V u).toLinearMap.restrictScalars R) ↔
      (↑u⁻¹ : F) • v ∈ M := by
  simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap,
    DistribMulAction.toLinearEquiv_apply, Units.smul_def]
  exact ⟨by rintro ⟨w, hw, rfl⟩; rwa [smul_smul, Units.inv_mul, one_smul],
    fun hv ↦ ⟨(↑u⁻¹ : F) • v, hv, by rw [smul_smul, Units.mul_inv, one_smul]⟩⟩

end ModuleHelpers

section ProjectiveLatticePairCore

open scoped Polynomial

namespace RatFunc

/-- A projective lattice pair $(L^+, L^-)$ in an $F(X)$-vector space $V$ consists of an
$F[X]$-submodule $L^+ \subseteq V$ and an $\mathcal{O}_\infty$-submodule $L^- \subseteq V$. -/
@[ext]
structure ProjectiveLatticePair (F V : Type*) [Field F] [DecidableEq (RatFunc F)]
    [AddCommGroup V] [Module F[X] V] [Module (RatFunc F) V] where
  /-- The finite-place $F[X]$-submodule $L^+ \subseteq V$. -/
  pos : Submodule F[X] V
  /-- The infinite-place $\mathcal{O}_\infty$-submodule $L^- \subseteq V$. -/
  neg : Submodule (inftyValuation F).valuationSubring V

namespace ProjectiveLatticePair

variable {F V : Type*} [Field F] [DecidableEq (RatFunc F)]
  [AddCommGroup V] [Module F[X] V] [Module (RatFunc F) V]

/-- Componentwise inclusion partial order on projective lattice pairs in $V$. -/
instance instPartialOrder : PartialOrder (ProjectiveLatticePair F V) where
  le L₁ L₂ := L₁.pos ≤ L₂.pos ∧ L₁.neg ≤ L₂.neg
  le_refl _ := ⟨le_refl _, le_refl _⟩
  le_trans _ _ _ h₁₂ h₂₃ := ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩
  le_antisymm _ _ h₁₂ h₂₁ :=
    ProjectiveLatticePair.ext (le_antisymm h₁₂.1 h₂₁.1) (le_antisymm h₁₂.2 h₂₁.2)

/-- Componentwise characterization of the partial order on projective lattice pairs. -/
@[simp, grind =]
lemma le_def (L₁ L₂ : ProjectiveLatticePair F V) :
    L₁ ≤ L₂ ↔ L₁.pos ≤ L₂.pos ∧ L₁.neg ≤ L₂.neg := Iff.rfl

/-- A projective lattice pair $(L^+, L^-)$ is a *full-rank projective lattice* in $V$ if both $L^+$
and $L^-$ are finitely generated over their base rings and span $V$ over $F(X)$. -/
def IsFullLattice (L : ProjectiveLatticePair F V) : Prop :=
  L.pos.FG ∧ Submodule.span (RatFunc F) (L.pos : Set V) = ⊤ ∧
    L.neg.FG ∧ Submodule.span (RatFunc F) (L.neg : Set V) = ⊤

/-- Definitional characterization of a full-rank projective lattice pair in terms of finite
generation and $F(X)$-spanning of both local submodules. -/
@[simp, grind =]
lemma isFullLattice_iff (L : ProjectiveLatticePair F V) :
    L.IsFullLattice ↔ L.pos.FG ∧ Submodule.span (RatFunc F) (L.pos : Set V) = ⊤ ∧
      L.neg.FG ∧ Submodule.span (RatFunc F) (L.neg : Set V) = ⊤ := Iff.rfl

/-- The finite-place $F[X]$-submodule $L^+$ of a full-rank projective lattice pair is finitely
generated. -/
lemma IsFullLattice.fg_pos {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) : L.pos.FG := hL.1

/-- The finite-place submodule $L^+$ of a full-rank projective lattice pair spans $V$ over
$F(X)$. -/
lemma IsFullLattice.span_pos {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) :
    Submodule.span (RatFunc F) (L.pos : Set V) = ⊤ := hL.2.1

/-- The infinite-place $\mathcal{O}_\infty$-submodule $L^-$ of a full-rank projective lattice pair
is finitely generated. -/
lemma IsFullLattice.fg_neg {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) : L.neg.FG :=
  hL.2.2.1

/-- The infinite-place submodule $L^-$ of a full-rank projective lattice pair spans $V$ over
$F(X)$. -/
lemma IsFullLattice.span_neg {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) :
    Submodule.span (RatFunc F) (L.neg : Set V) = ⊤ := hL.2.2.2

/-- The diagonal projective lattice pair $\mathcal{O}_b(k)$ associated to an $F(X)$-basis $b$ of
$V$ and slope tuple $k : \iota \to \mathbb{Z}$. -/
noncomputable def ofBasis {ι : Type*} (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) :
    ProjectiveLatticePair F V where
  pos := Submodule.span F[X] (Set.range b)
  neg := Submodule.span (inftyValuation F).valuationSubring
    (Set.range fun i ↦ ((RatFunc.X : RatFunc F) ^ (k i)) • b i)

/-- Definitional unfolding of the diagonal projective lattice pair $\mathcal{O}_b(k)$. -/
lemma ofBasis_def {ι : Type*} (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) :
    ofBasis (F := F) b k = ⟨Submodule.span F[X] (Set.range b),
      Submodule.span (inftyValuation F).valuationSubring
        (Set.range fun i ↦ ((RatFunc.X : RatFunc F) ^ (k i)) • b i)⟩ := rfl

/-- The finite-place submodule of $\mathcal{O}_b(k)$ is the $F[X]$-span of the basis $b$. -/
@[simp, grind =]
lemma ofBasis_pos {ι : Type*} (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) :
    (ofBasis (F := F) b k).pos = Submodule.span F[X] (Set.range b) := rfl

/-- The infinite-place submodule of $\mathcal{O}_b(k)$ is the $\mathcal{O}_\infty$-span of the
scaled basis vectors $X^{k_i} b_i$. -/
@[simp, grind =]
lemma ofBasis_neg {ι : Type*} (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) :
    (ofBasis (F := F) b k).neg = Submodule.span (inftyValuation F).valuationSubring
      (Set.range fun i ↦ ((RatFunc.X : RatFunc F) ^ (k i)) • b i) := rfl

/-- The trivial projective lattice pair $\mathcal{O}_b^{\mathrm{triv}} = \mathcal{O}_b(0)$
associated to an $F(X)$-basis $b$ of $V$. -/
noncomputable def trivial {ι : Type*} (b : Module.Basis ι (RatFunc F) V) :
    ProjectiveLatticePair F V := ofBasis b 0

/-- Definitional unfolding of the trivial projective lattice pair $\mathcal{O}_b^{\mathrm{triv}}$ as
$\mathcal{O}_b(0)$. -/
lemma trivial_def {ι : Type*} (b : Module.Basis ι (RatFunc F) V) :
    trivial (F := F) b = ofBasis b 0 := rfl

/-- The finite-place submodule of $\mathcal{O}_b^{\mathrm{triv}}$ is the $F[X]$-span of $b$. -/
lemma trivial_pos {ι : Type*} (b : Module.Basis ι (RatFunc F) V) :
    (trivial (F := F) b).pos = Submodule.span F[X] (Set.range b) := rfl

/-- The infinite-place submodule of $\mathcal{O}_b^{\mathrm{triv}}$ is the
$\mathcal{O}_\infty$-span of $b$. -/
lemma trivial_neg {ι : Type*} (b : Module.Basis ι (RatFunc F) V) :
    (trivial (F := F) b).neg =
      Submodule.span (inftyValuation F).valuationSubring (Set.range b) := by simp [trivial_def]

/-- Twisting a projective lattice pair at infinity by $k \in \mathbb{Z}$, replacing $L^-$ by
$X^k \cdot L^-$ while keeping $L^+$ unchanged. -/
noncomputable def twist (L : ProjectiveLatticePair F V) (k : ℤ) : ProjectiveLatticePair F V where
  pos := L.pos
  neg := L.neg.map ((DistribMulAction.toLinearEquiv (RatFunc F) V
    (Units.mk0 (RatFunc.X : RatFunc F)
      (RatFunc.X_ne_zero (K := F)) ^ k)).toLinearMap.restrictScalars
    (inftyValuation F).valuationSubring)

/-- Definitional unfolding of the infinite-place twist $L(k)$ of a projective lattice pair. -/
lemma twist_def (L : ProjectiveLatticePair F V) (k : ℤ) :
    L.twist k = ⟨L.pos, L.neg.map ((DistribMulAction.toLinearEquiv (RatFunc F) V
      (Units.mk0 (RatFunc.X : RatFunc F)
        (RatFunc.X_ne_zero (K := F)) ^ k)).toLinearMap.restrictScalars
      (inftyValuation F).valuationSubring)⟩ := rfl

/-- Twisting a projective lattice pair at infinity leaves its finite-place submodule unchanged. -/
@[simp, grind =]
lemma twist_pos (L : ProjectiveLatticePair F V) (k : ℤ) : (L.twist k).pos = L.pos := rfl

/-- The infinite-place submodule of the twist $L(k)$ is the image of $L^-$ under multiplication by
$X^k$. -/
lemma twist_neg (L : ProjectiveLatticePair F V) (k : ℤ) :
    (L.twist k).neg = L.neg.map ((DistribMulAction.toLinearEquiv (RatFunc F) V
      (Units.mk0 (RatFunc.X : RatFunc F)
        (RatFunc.X_ne_zero (K := F)) ^ k)).toLinearMap.restrictScalars
      (inftyValuation F).valuationSubring) := rfl

/-- Membership criterion in the infinite-place submodule of $L(k)$: $v \in L(k)^-$ iff
$X^{-k} v \in L^-$. -/
@[simp, grind =]
lemma mem_twist_neg_iff (L : ProjectiveLatticePair F V) (k : ℤ) (v : V) :
    v ∈ (L.twist k).neg ↔ ((RatFunc.X : RatFunc F) ^ (-k)) • v ∈ L.neg := by
  simpa [twist_neg, zpow_neg] using mem_map_unit_smul_iff L.neg
    (Units.mk0 (RatFunc.X : RatFunc F) (RatFunc.X_ne_zero (K := F)) ^ k) v

/-- Twisting a projective lattice pair by $0$ acts as the identity. -/
@[simp, grind =]
lemma twist_zero (L : ProjectiveLatticePair F V) : L.twist 0 = L := by ext v <;> simp

/-- Additivity of successive infinite-place twists: $(L(k_1))(k_2) = L(k_1 + k_2)$. -/
lemma twist_twist (L : ProjectiveLatticePair F V) (k₁ k₂ : ℤ) :
    (L.twist k₁).twist k₂ = L.twist (k₁ + k₂) := by
  ext v; · rfl
  rw [mem_twist_neg_iff, mem_twist_neg_iff, mem_twist_neg_iff, smul_smul,
    ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), neg_add_rev, add_comm (-k₂)]

/-- Scaling the infinite-place lattice $L^-$ by $a \in F(X)^\times$. -/
noncomputable def scaleNeg (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    ProjectiveLatticePair F V where
  pos := L.pos
  neg := L.neg.map ((DistribMulAction.toLinearEquiv (RatFunc F) V a).toLinearMap.restrictScalars
    (inftyValuation F).valuationSubring)

/-- Definitional unfolding of the infinite-place scaling of a projective lattice pair by
$a \in F(X)^\times$. -/
lemma scaleNeg_def (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    L.scaleNeg a = ⟨L.pos, L.neg.map
      ((DistribMulAction.toLinearEquiv (RatFunc F) V a).toLinearMap.restrictScalars
        (inftyValuation F).valuationSubring)⟩ := rfl

/-- Scaling a projective lattice pair at infinity leaves its finite-place submodule unchanged. -/
@[simp, grind =]
lemma scaleNeg_pos (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    (L.scaleNeg a).pos = L.pos := rfl

/-- The infinite-place submodule of `L.scaleNeg a` is the image of $L^-$ under multiplication by
$a \in F(X)^\times$. -/
lemma scaleNeg_neg (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    (L.scaleNeg a).neg =
      L.neg.map ((DistribMulAction.toLinearEquiv (RatFunc F) V a).toLinearMap.restrictScalars
        (inftyValuation F).valuationSubring) := rfl

/-- Membership criterion in the infinite-place submodule of `L.scaleNeg a`:
$v \in (a \cdot_\infty L)^-$ iff $a^{-1} v \in L^-$. -/
@[simp, grind =]
lemma mem_scaleNeg_neg_iff (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) (v : V) :
    v ∈ (L.scaleNeg a).neg ↔ (↑a⁻¹ : RatFunc F) • v ∈ L.neg := mem_map_unit_smul_iff L.neg a v

/-- Scaling $L^-$ by $a \in F(X)^\times$ coincides with twisting at infinity by $\deg(a)$. -/
theorem scaleNeg_eq_twist_intDegree (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    L.scaleNeg a = L.twist (a : RatFunc F).intDegree := by
  ext v; · rfl
  rw [mem_scaleNeg_neg_iff, mem_twist_neg_iff]
  let d := (a : RatFunc F).intDegree
  have hainv_ne : (↑a⁻¹ : RatFunc F) ≠ 0 := a⁻¹.ne_zero
  have hzd : (RatFunc.X : RatFunc F) ^ d ≠ 0 := zpow_ne_zero d (RatFunc.X_ne_zero (K := F))
  obtain ⟨u, hu⟩ := isUnit_inftySubring_of_intDegree_eq_zero (mul_ne_zero hainv_ne hzd) (by
    rw [intDegree_mul hainv_ne hzd, Units.val_inv_eq_inv_val, intDegree_inv, intDegree_X_zpow]
    omega)
  have hsmul : (↑a⁻¹ : RatFunc F) • v =
      (u : (inftyValuation F).valuationSubring) • (((RatFunc.X : RatFunc F) ^ (-d)) • v) := by
    rw [inftyValuationSubring_smul_def, hu, smul_smul, mul_assoc,
      ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), add_neg_cancel, zpow_zero, mul_one]
  rw [hsmul]
  refine ⟨fun h ↦ ?_, fun h ↦ L.neg.smul_mem (u : (inftyValuation F).valuationSubring) h⟩
  have h' := L.neg.smul_mem (↑(u⁻¹) : (inftyValuation F).valuationSubring) h
  rwa [smul_smul, Units.inv_mul, one_smul] at h'

/-- Scaling the infinite-place submodule of a projective lattice pair by $1$ acts as the
identity. -/
@[simp, grind =]
lemma scaleNeg_one (L : ProjectiveLatticePair F V) : L.scaleNeg 1 = L := by ext v <;> simp

/-- Twisting a full-rank projective lattice pair at infinity by $k \in \mathbb{Z}$ yields a
full-rank projective lattice pair. -/
lemma IsFullLattice.twist {L : ProjectiveLatticePair F V} (h : L.IsFullLattice) (k : ℤ) :
    (L.twist k).IsFullLattice :=
  ⟨h.fg_pos, h.span_pos, h.fg_neg.map _, span_map_restrictScalars_eq_top
    (DistribMulAction.toLinearEquiv (RatFunc F) V
      (Units.mk0 (RatFunc.X : RatFunc F) (RatFunc.X_ne_zero (K := F)) ^ k)) h.span_neg⟩

/-- Twisting at infinity preserves full-rank projective lattices. -/
@[grind =]
lemma isFullLattice_twist_iff (L : ProjectiveLatticePair F V) (k : ℤ) :
    (L.twist k).IsFullLattice ↔ L.IsFullLattice :=
  ⟨fun h ↦ by simpa [twist_twist] using h.twist (-k), fun h ↦ h.twist k⟩

/-- Scaling $L^-$ by a unit in $F(X)^\times$ preserves full-rank projective lattices. -/
@[grind =]
lemma isFullLattice_scaleNeg_iff (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    (L.scaleNeg a).IsFullLattice ↔ L.IsFullLattice := by
  rw [scaleNeg_eq_twist_intDegree, isFullLattice_twist_iff]

/-- Coordinate characterization of membership in the infinite-place submodule of $\mathcal{O}_b(k)$
for a finite $F(X)$-basis $b$. -/
lemma mem_ofBasis_neg_iff {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V)
    (k : ι → ℤ) (v : V) :
    v ∈ (ofBasis (F := F) b k).neg ↔
      ∀ i, ((RatFunc.X : RatFunc F) ^ (-k i)) * b.repr v i ∈
        (inftyValuation F).valuationSubring := by
  cases nonempty_fintype ι
  rw [ofBasis_neg, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨?_, fun h ↦ ⟨fun i ↦ ⟨_, h i⟩, ?_⟩⟩
  · rintro ⟨c, rfl⟩ i
    have hsmul : ∑ j, c j • (((RatFunc.X : RatFunc F) ^ (k j)) • b j) =
        ∑ j, ((c j : RatFunc F) * (RatFunc.X : RatFunc F) ^ (k j)) • b j :=
      Finset.sum_congr rfl fun j _ ↦ smul_inftyValuationSubring_smul (c j) _ _
    rw [hsmul, b.repr_finset_sum_smul, mul_comm, mul_assoc,
      ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), add_neg_cancel, zpow_zero, mul_one]
    exact (c i).property
  · conv_rhs => rw [← b.sum_repr v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_inftyValuationSubring_smul]; dsimp only
    rw [mul_comm _ (b.repr v i), mul_assoc,
      ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), neg_add_cancel, zpow_zero, mul_one]

/-- Coordinate characterization of membership in the infinite-place submodule of
$\mathcal{O}_b^{\mathrm{triv}}$ for a finite $F(X)$-basis $b$. -/
@[simp, grind =]
lemma mem_trivial_neg_iff {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V) (v : V) :
    v ∈ (trivial (F := F) b).neg ↔
      ∀ i, b.repr v i ∈ (inftyValuation F).valuationSubring := by
  simpa [trivial_def] using mem_ofBasis_neg_iff (F := F) b 0 v

/-- Every full-rank projective lattice pair admits a finite $F(X)$-basis of $V$ generating $L^-$
over $\mathcal{O}_\infty$. -/
theorem IsFullLattice.exists_basis_neg {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) :
    ∃ b : Module.Basis (Fin (Module.finrank (RatFunc F) V)) (RatFunc F) V,
      Submodule.span (inftyValuation F).valuationSubring (Set.range b) = L.neg :=
  exists_basis_span_eq_of_fg_of_span_eq_top hL.fg_neg hL.span_neg

/-- Any $F(X)$-vector space carrying a full-rank projective lattice pair is finite-dimensional. -/
theorem IsFullLattice.finiteDimensional {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) :
    FiniteDimensional (RatFunc F) V :=
  let ⟨b, _⟩ := hL.exists_basis_neg; Module.Finite.of_basis b

end ProjectiveLatticePair

end RatFunc

end ProjectiveLatticePairCore

section ProjectiveLatticePairOperations

open scoped Polynomial

namespace RatFunc.ProjectiveLatticePair

variable {F V W : Type*} [Field F] [DecidableEq (RatFunc F)]
  [AddCommGroup V] [Module F[X] V] [Module (RatFunc F) V] [IsScalarTower F[X] (RatFunc F) V]
  [AddCommGroup W] [Module F[X] W] [Module (RatFunc F) W] [IsScalarTower F[X] (RatFunc F) W]

/-- Transport of a projective lattice pair along an $F(X)$-linear isomorphism. -/
noncomputable def map (f : V ≃ₗ[RatFunc F] W) (L : ProjectiveLatticePair F V) :
    ProjectiveLatticePair F W where
  pos := L.pos.map (f.toLinearMap.restrictScalars F[X])
  neg := L.neg.map (f.toLinearMap.restrictScalars (inftyValuation F).valuationSubring)

/-- Definitional unfolding of transporting a projective lattice pair along an $F(X)$-linear
isomorphism. -/
lemma map_def (f : V ≃ₗ[RatFunc F] W) (L : ProjectiveLatticePair F V) :
    L.map f = ⟨L.pos.map (f.toLinearMap.restrictScalars F[X]),
      L.neg.map (f.toLinearMap.restrictScalars (inftyValuation F).valuationSubring)⟩ := rfl

/-- The finite-place submodule of `L.map f` is the image of $L^+$ under $f$. -/
lemma map_pos (f : V ≃ₗ[RatFunc F] W) (L : ProjectiveLatticePair F V) :
    (L.map f).pos = L.pos.map (f.toLinearMap.restrictScalars F[X]) := rfl

/-- The infinite-place submodule of `L.map f` is the image of $L^-$ under $f$. -/
lemma map_neg (f : V ≃ₗ[RatFunc F] W) (L : ProjectiveLatticePair F V) :
    (L.map f).neg =
      L.neg.map (f.toLinearMap.restrictScalars (inftyValuation F).valuationSubring) := rfl

/-- Membership criterion in the finite-place submodule of `L.map f`: $w \in f(L)^+$ iff
$f^{-1}(w) \in L^+$. -/
@[simp, grind =]
lemma mem_map_pos_iff (f : V ≃ₗ[RatFunc F] W) (L : ProjectiveLatticePair F V) (w : W) :
    w ∈ (L.map f).pos ↔ f.symm w ∈ L.pos := by
  simp only [map, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap]
  exact ⟨by rintro ⟨v, hv, rfl⟩; simpa using hv, fun hw ↦ ⟨f.symm w, hw, f.apply_symm_apply w⟩⟩

/-- Membership criterion in the infinite-place submodule of `L.map f`: $w \in f(L)^-$ iff
$f^{-1}(w) \in L^-$. -/
@[simp, grind =]
lemma mem_map_neg_iff (f : V ≃ₗ[RatFunc F] W) (L : ProjectiveLatticePair F V) (w : W) :
    w ∈ (L.map f).neg ↔ f.symm w ∈ L.neg := by
  simp only [map, Submodule.mem_map, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap]
  exact ⟨by rintro ⟨v, hv, rfl⟩; simpa using hv, fun hw ↦ ⟨f.symm w, hw, f.apply_symm_apply w⟩⟩

/-- Transporting a projective lattice pair along the identity isomorphism leaves it unchanged. -/
@[simp, grind =]
lemma map_refl (L : ProjectiveLatticePair F V) : L.map (LinearEquiv.refl (RatFunc F) V) = L := by
  ext v <;> simp

/-- Functoriality of projective lattice transport under composition of $F(X)$-linear
isomorphisms. -/
lemma map_trans (f : V ≃ₗ[RatFunc F] W) {U : Type*} [AddCommGroup U] [Module F[X] U]
    [Module (RatFunc F) U] [IsScalarTower F[X] (RatFunc F) U] (g : W ≃ₗ[RatFunc F] U)
    (L : ProjectiveLatticePair F V) :
    (L.map f).map g = L.map (f.trans g) := by ext u <;> simp

/-- Scaling the finite-place lattice $L^+$ by $a \in F(X)^\times$. -/
noncomputable def scalePos (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    ProjectiveLatticePair F V where
  pos := L.pos.map ((DistribMulAction.toLinearEquiv (RatFunc F) V a).toLinearMap.restrictScalars
    F[X])
  neg := L.neg

/-- Definitional unfolding of the finite-place scaling of a projective lattice pair by
$a \in F(X)^\times$. -/
lemma scalePos_def (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    L.scalePos a = ⟨L.pos.map
      ((DistribMulAction.toLinearEquiv (RatFunc F) V a).toLinearMap.restrictScalars F[X]),
      L.neg⟩ := rfl

/-- The finite-place submodule of `L.scalePos a` is the image of $L^+$ under multiplication by
$a \in F(X)^\times$. -/
lemma scalePos_pos (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    (L.scalePos a).pos =
      L.pos.map ((DistribMulAction.toLinearEquiv (RatFunc F) V a).toLinearMap.restrictScalars
        F[X]) := rfl

/-- Scaling a projective lattice pair at finite places leaves its infinite-place submodule
unchanged. -/
@[simp, grind =]
lemma scalePos_neg (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    (L.scalePos a).neg = L.neg := rfl

/-- Membership criterion in the finite-place submodule of `L.scalePos a`:
$v \in (a \cdot_+ L)^+$ iff $a^{-1} v \in L^+$. -/
@[simp, grind =]
lemma mem_scalePos_pos_iff (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) (v : V) :
    v ∈ (L.scalePos a).pos ↔ (↑a⁻¹ : RatFunc F) • v ∈ L.pos := mem_map_unit_smul_iff L.pos a v

/-- Scaling the finite-place submodule of a projective lattice pair by $1$ acts as the
identity. -/
@[simp, grind =]
lemma scalePos_one (L : ProjectiveLatticePair F V) : L.scalePos 1 = L := by ext v <;> simp

/-- Scaling $L^+$ by $a$ and transporting by $a^{-1}$ coincides with scaling $L^-$ by $a^{-1}$. -/
theorem map_smul_scalePos_eq_scaleNeg (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    (L.scalePos a).map (DistribMulAction.toLinearEquiv (RatFunc F) V a⁻¹) = L.scaleNeg a⁻¹ := by
  ext v
  · rw [mem_map_pos_iff, mem_scalePos_pos_iff, scaleNeg_pos,
      DistribMulAction.toLinearEquiv_symm_apply, inv_inv, Units.smul_def, smul_smul,
      Units.inv_mul, one_smul]
  · rw [mem_map_neg_iff, scalePos_neg, mem_scaleNeg_neg_iff,
      DistribMulAction.toLinearEquiv_symm_apply, inv_inv, Units.smul_def]

/-- Transporting a full-rank projective lattice pair along an $F(X)$-linear isomorphism yields a
full-rank projective lattice pair. -/
lemma IsFullLattice.map {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice)
    (f : V ≃ₗ[RatFunc F] W) : (L.map f).IsFullLattice :=
  ⟨hL.fg_pos.map _, span_map_restrictScalars_eq_top f hL.span_pos,
   hL.fg_neg.map _, span_map_restrictScalars_eq_top f hL.span_neg⟩

/-- Transport along an $F(X)$-linear isomorphism preserves full-rank projective lattices. -/
@[grind =]
lemma isFullLattice_map_iff (f : V ≃ₗ[RatFunc F] W) (L : ProjectiveLatticePair F V) :
    (L.map f).IsFullLattice ↔ L.IsFullLattice :=
  ⟨fun h ↦ by simpa [map_trans] using h.map f.symm, fun h ↦ h.map f⟩

/-- Every diagonal projective lattice pair $\mathcal{O}_b(k)$ on a finite $F(X)$-basis $b$ is a
full-rank projective lattice. -/
lemma isFullLattice_ofBasis {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V)
    (k : ι → ℤ) : (ofBasis (F := F) b k).IsFullLattice := by
  refine ⟨Submodule.fg_span (Set.finite_range b), ?_, Submodule.fg_span (Set.finite_range _), ?_⟩
  · rw [ofBasis_pos, Submodule.span_span_of_tower, b.span_eq]
  · rw [ofBasis_neg, eq_top_iff, ← b.span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hsmul := Submodule.smul_mem
      (Submodule.span (RatFunc F)
        ((Submodule.span (inftyValuation F).valuationSubring
          (Set.range fun j ↦ ((RatFunc.X : RatFunc F) ^ (k j)) • b j) :
          Submodule (inftyValuation F).valuationSubring V) : Set V))
      ((RatFunc.X : RatFunc F) ^ (-k i)) (Submodule.subset_span (Submodule.subset_span ⟨i, rfl⟩))
    rwa [smul_smul, ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), neg_add_cancel, zpow_zero,
      one_smul] at hsmul

/-- Every trivial projective lattice pair $\mathcal{O}_b^{\mathrm{triv}}$ on a finite $F(X)$-basis
$b$ is a full-rank projective lattice. -/
lemma isFullLattice_trivial {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V) :
    (trivial (F := F) b).IsFullLattice := isFullLattice_ofBasis b 0

/-- Scaling $L^+$ by a unit in $F(X)^\times$ preserves full-rank projective lattices. -/
@[grind =]
lemma isFullLattice_scalePos_iff (L : ProjectiveLatticePair F V) (a : (RatFunc F)ˣ) :
    (L.scalePos a).IsFullLattice ↔ L.IsFullLattice := by
  rw [← isFullLattice_map_iff (DistribMulAction.toLinearEquiv (RatFunc F) V a⁻¹),
    map_smul_scalePos_eq_scaleNeg, isFullLattice_scaleNeg_iff]

/-- Positive non-vacuity witness: $F(X)^2$ carries a full-rank projective lattice pair. -/
theorem exists_isFullLattice_pi_fin_two :
    ∃ L : ProjectiveLatticePair F (Fin 2 → RatFunc F), L.IsFullLattice :=
  ⟨trivial (Pi.basisFun (RatFunc F) (Fin 2)), isFullLattice_trivial _⟩

/-- Negative non-tautology witness: $(0, 0)$ in $F(X)^2$ is not a full-rank projective lattice. -/
theorem exists_not_isFullLattice_pi_fin_two :
    ∃ L : ProjectiveLatticePair F (Fin 2 → RatFunc F), ¬ L.IsFullLattice := by
  refine ⟨⟨⊥, ⊥⟩, fun h ↦ ?_⟩
  have h1 : (1 : Fin 2 → RatFunc F) ∈ Submodule.span (RatFunc F)
      ((⊥ : Submodule F[X] (Fin 2 → RatFunc F)) : Set (Fin 2 → RatFunc F)) :=
    h.span_pos ▸ Submodule.mem_top
  simp at h1

end RatFunc.ProjectiveLatticePair

end ProjectiveLatticePairOperations

section GlobalSections

open scoped Polynomial

namespace RatFunc.ProjectiveLatticePair

variable {F V W : Type*} [Field F] [DecidableEq (RatFunc F)]
  [AddCommGroup V] [Module F V] [Module F[X] V] [Module (RatFunc F) V]
  [IsScalarTower F F[X] V] [IsScalarTower F (RatFunc F) V]
  [AddCommGroup W] [Module F W] [Module F[X] W] [Module (RatFunc F) W]
  [IsScalarTower F F[X] W] [IsScalarTower F (RatFunc F) W]

/-- For $m \in \mathbb{Z}$, the twisted global section $F$-subspace
$H^0(L, m) = \{v \in V \mid v \in L^+ \wedge X^{-m} \cdot v \in L^-\}$. -/
noncomputable def globalSection (L : ProjectiveLatticePair F V) (m : ℤ) : Submodule F V where
  carrier := {v : V | v ∈ L.pos ∧ ((RatFunc.X : RatFunc F) ^ (-m)) • v ∈ L.neg}
  add_mem' hx hy := ⟨L.pos.add_mem hx.1 hy.1, by rw [smul_add]; exact L.neg.add_mem hx.2 hy.2⟩
  zero_mem' := ⟨L.pos.zero_mem, by rw [smul_zero]; exact L.neg.zero_mem⟩
  smul_mem' c x hx := ⟨IsScalarTower.algebraMap_smul F[X] c x ▸ L.pos.smul_mem _ hx.1, by
    have hcomm : ((RatFunc.X : RatFunc F) ^ (-m)) • (c • x) =
        c • (((RatFunc.X : RatFunc F) ^ (-m)) • x) := by
      rw [← IsScalarTower.algebraMap_smul (RatFunc F) c x,
        ← IsScalarTower.algebraMap_smul (RatFunc F) c, smul_smul, mul_comm, smul_smul]
    rw [hcomm, ← IsScalarTower.algebraMap_smul (inftyValuation F).valuationSubring c]
    exact L.neg.smul_mem _ hx.2⟩

/-- Underlying carrier set of the twisted global section space $H^0(L, m)$. -/
@[simp, grind =]
lemma coe_globalSection (L : ProjectiveLatticePair F V) (m : ℤ) :
    (L.globalSection m : Set V) =
      {v : V | v ∈ L.pos ∧ ((RatFunc.X : RatFunc F) ^ (-m)) • v ∈ L.neg} := rfl

/-- Membership criterion in the twisted global section space $H^0(L, m)$: $v \in H^0(L, m)$ iff
$v \in L^+$ and $X^{-m} v \in L^-$. -/
@[simp, grind =]
lemma mem_globalSection_iff (L : ProjectiveLatticePair F V) (m : ℤ) (v : V) :
    v ∈ L.globalSection m ↔ v ∈ L.pos ∧ ((RatFunc.X : RatFunc F) ^ (-m)) • v ∈ L.neg := Iff.rfl

/-- Twisted global sections of $\mathcal{O}_b^{\mathrm{triv}}$ coincide with those of
$\mathcal{O}_b(0)$. -/
lemma globalSection_trivial_eq_ofBasis {ι : Type*} (b : Module.Basis ι (RatFunc F) V) (m : ℤ) :
    (trivial (F := F) b).globalSection m = (ofBasis (F := F) b 0).globalSection m := rfl

/-- Monotonicity of $H^0(L, m)$ in the projective lattice pair $L$. -/
lemma globalSection_mono_left {L₁ L₂ : ProjectiveLatticePair F V} (h : L₁ ≤ L₂) (m : ℤ) :
    L₁.globalSection m ≤ L₂.globalSection m := fun _ hv ↦ ⟨h.1 hv.1, h.2 hv.2⟩

/-- Monotonicity of $H^0(L, m)$ in the twist parameter $m \in \mathbb{Z}$. -/
lemma globalSection_mono_right (L : ProjectiveLatticePair F V) {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) :
    L.globalSection m₁ ≤ L.globalSection m₂ := by
  intro v hv
  have hmem := X_zpow_mem_inftyValuationSubring_of_nonpos (F := F) (sub_nonpos.mpr hm)
  have hsmul : ((RatFunc.X : RatFunc F) ^ (-m₂)) • v =
      (⟨(RatFunc.X : RatFunc F) ^ (m₁ - m₂), hmem⟩ : (inftyValuation F).valuationSubring) •
        (((RatFunc.X : RatFunc F) ^ (-m₁)) • v) := by
    rw [inftyValuationSubring_smul_def]; dsimp only
    rw [smul_smul, ← zpow_add₀ (RatFunc.X_ne_zero (K := F))]; congr 2; omega
  exact ⟨hv.1, hsmul ▸ L.neg.smul_mem _ hv.2⟩

/-- Shifting $L$ by an infinite-place twist $k$ shifts the twisted global sections by $k$:
$H^0(L(k), m) = H^0(L, m + k)$. -/
@[simp, grind =]
lemma globalSection_twist (L : ProjectiveLatticePair F V) (k m : ℤ) :
    (L.twist k).globalSection m = L.globalSection (m + k) := by
  ext v; rw [mem_globalSection_iff, mem_globalSection_iff, twist_pos, mem_twist_neg_iff, smul_smul,
    ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), neg_add_rev]

/-- Canonical $F$-linear isomorphism between $H^0(L, m)$ and $H^0(f(L), m)$ induced by an
$F(X)$-linear isomorphism $f : V \xrightarrow{\sim} W$. -/
noncomputable def globalSectionMapEquiv [IsScalarTower F[X] (RatFunc F) V]
    [IsScalarTower F[X] (RatFunc F) W] (f : V ≃ₗ[RatFunc F] W)
    (L : ProjectiveLatticePair F V) (m : ℤ) :
    L.globalSection m ≃ₗ[F] (L.map f).globalSection m where
  toFun x := ⟨f x, by simpa only [mem_globalSection_iff, mem_map_pos_iff, mem_map_neg_iff,
    LinearEquiv.symm_apply_apply, ← map_smul] using x.property⟩
  invFun y := ⟨f.symm y, by simpa only [mem_globalSection_iff, mem_map_pos_iff, mem_map_neg_iff,
    ← map_smul] using y.property⟩
  map_add' x y := Subtype.ext (map_add f x.val y.val)
  map_smul' c x := Subtype.ext (f.toLinearMap.map_smul_of_tower c x.val)
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv y := Subtype.ext (f.apply_symm_apply y.val)

/-- Underlying vector value of the transport isomorphism $H^0(L, m) \xrightarrow{\sim}
H^0(f(L), m)$. -/
@[simp, grind =]
lemma coe_globalSectionMapEquiv_apply [IsScalarTower F[X] (RatFunc F) V]
    [IsScalarTower F[X] (RatFunc F) W] (f : V ≃ₗ[RatFunc F] W)
    (L : ProjectiveLatticePair F V) (m : ℤ) (x : L.globalSection m) :
    ((globalSectionMapEquiv f L m x : (L.map f).globalSection m) : W) = f x := rfl

/-- Underlying vector value of the inverse transport isomorphism $H^0(f(L), m) \xrightarrow{\sim}
H^0(L, m)$. -/
@[simp, grind =]
lemma coe_globalSectionMapEquiv_symm_apply [IsScalarTower F[X] (RatFunc F) V]
    [IsScalarTower F[X] (RatFunc F) W] (f : V ≃ₗ[RatFunc F] W)
    (L : ProjectiveLatticePair F V) (m : ℤ) (y : (L.map f).globalSection m) :
    ((globalSectionMapEquiv f L m).symm y : V) = f.symm y := rfl

end RatFunc.ProjectiveLatticePair

end GlobalSections

section DiagonalModelBases

open scoped Polynomial

namespace RatFunc.ProjectiveLatticePair

variable {F V : Type*} [Field F] [DecidableEq (RatFunc F)]
  [AddCommGroup V] [Module F[X] V] [Module (RatFunc F) V] [IsScalarTower F[X] (RatFunc F) V]

/-- Coordinate characterization of membership in the finite-place submodule of $\mathcal{O}_b(k)$
for a finite $F(X)$-basis $b$. -/
lemma mem_ofBasis_pos_iff {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V)
    (k : ι → ℤ) (v : V) :
    v ∈ (ofBasis (F := F) b k).pos ↔
      ∀ i, ∃ p : F[X], b.repr v i = algebraMap F[X] (RatFunc F) p := by
  cases nonempty_fintype ι
  rw [ofBasis_pos, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨c, rfl⟩ i
    have hsmul : ∑ j, c j • b j = ∑ j, (algebraMap F[X] (RatFunc F) (c j)) • b j :=
      Finset.sum_congr rfl fun j _ ↦ (IsScalarTower.algebraMap_smul _ _ _).symm
    exact ⟨c i, by rw [hsmul, b.repr_finset_sum_smul]⟩
  · choose c hc using h
    refine ⟨c, ?_⟩; conv_rhs => rw [← b.sum_repr v]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hc i, IsScalarTower.algebraMap_smul]

/-- Coordinate characterization of membership in the finite-place submodule of
$\mathcal{O}_b^{\mathrm{triv}}$ for a finite $F(X)$-basis $b$. -/
@[simp, grind =]
lemma mem_trivial_pos_iff {ι : Type*} [Finite ι] (b : Module.Basis ι (RatFunc F) V) (v : V) :
    v ∈ (trivial (F := F) b).pos ↔
      ∀ i, ∃ p : F[X], b.repr v i = algebraMap F[X] (RatFunc F) p :=
  mem_ofBasis_pos_iff (F := F) b 0 v

/-- Every full-rank projective lattice pair admits a finite $F(X)$-basis of $V$ generating $L^+$
over $F[X]$. -/
theorem IsFullLattice.exists_basis_pos {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) :
    ∃ b : Module.Basis (Fin (Module.finrank (RatFunc F) V)) (RatFunc F) V,
      Submodule.span F[X] (Set.range b) = L.pos :=
  exists_basis_span_eq_of_fg_of_span_eq_top hL.fg_pos hL.span_pos

/-- Multiplying $f \in F(X)$ of integer degree at most $M$ by $X^{-M}$ lands in
$\mathcal{O}_\infty$. -/
lemma X_zpow_neg_mul_mem_inftyValuationSubring {f : RatFunc F} {M : ℤ} (hf : f.intDegree ≤ M) :
    ((RatFunc.X : RatFunc F) ^ (-M)) * f ∈ (inftyValuation F).valuationSubring := by
  rw [mem_inftySubring_iff]
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  · rw [intDegree_mul (zpow_ne_zero (-M) (RatFunc.X_ne_zero (K := F))) hf0, intDegree_X_zpow]; omega

private lemma X_zpow_neg_sum_max_intDegree_mul_mem {ι κ : Type*} [Fintype ι] [Fintype κ]
    (g : ι → κ → RatFunc F) (i : ι) (j : κ) :
    (RatFunc.X : RatFunc F) ^ (-∑ i' : ι, ∑ j' : κ, max (0 : ℤ) (g i' j').intDegree) *
      g i j ∈ (inftyValuation F).valuationSubring := by
  refine X_zpow_neg_mul_mem_inftyValuationSubring ?_
  have h1 : max (0 : ℤ) (g i j).intDegree ≤ ∑ k : κ, max (0 : ℤ) (g i k).intDegree :=
    Finset.single_le_sum (fun _ _ ↦ le_max_left (0 : ℤ) _) (Finset.mem_univ j)
  have h2 : ∑ k : κ, max (0 : ℤ) (g i k).intDegree ≤
      ∑ i' : ι, ∑ j' : κ, max (0 : ℤ) (g i' j').intDegree :=
    Finset.single_le_sum (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ le_max_left (0 : ℤ) _)
      (Finset.mem_univ i)
  exact (le_max_right (0 : ℤ) _).trans (h1.trans h2)

/-- Every full-rank projective lattice pair in $V$ is sandwiched between two constant-slope
diagonal projective lattice pairs $\mathcal{O}_b(a) \le L \le \mathcal{O}_b(c)$. -/
theorem IsFullLattice.exists_ofBasis_le_and_le {L : ProjectiveLatticePair F V}
    (hL : L.IsFullLattice) :
    ∃ (b : Module.Basis (Fin (Module.finrank (RatFunc F) V)) (RatFunc F) V) (a c : ℤ),
      ofBasis (F := F) b (fun _ ↦ a) ≤ L ∧ L ≤ ofBasis (F := F) b (fun _ ↦ c) := by
  obtain ⟨b, hb⟩ := hL.exists_basis_pos
  obtain ⟨bneg, hbneg⟩ := hL.exists_basis_neg
  let M : ℤ := ∑ i : Fin (Module.finrank (RatFunc F) V),
    ∑ j : Fin (Module.finrank (RatFunc F) V), max (0 : ℤ) (bneg.repr (b i) j).intDegree
  let N : ℤ := ∑ j : Fin (Module.finrank (RatFunc F) V),
    ∑ i : Fin (Module.finrank (RatFunc F) V), max (0 : ℤ) (b.repr (bneg j) i).intDegree
  refine ⟨b, -M, N, ⟨hb.le, ?_⟩, ⟨hb.ge, ?_⟩⟩
  · rw [ofBasis_neg, ← hbneg, Submodule.span_le]; rintro _ ⟨i, rfl⟩; dsimp only
    have hmem (j) := X_zpow_neg_sum_max_intDegree_mul_mem (fun i' j' ↦ bneg.repr (b i') j') i j
    have hsum : ((RatFunc.X : RatFunc F) ^ (-M)) • b i =
        ∑ j, (⟨(RatFunc.X : RatFunc F) ^ (-M) * bneg.repr (b i) j, hmem j⟩ :
          (inftyValuation F).valuationSubring) • bneg j := by
      conv_lhs => rw [← bneg.sum_repr (b i), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ smul_smul _ _ _
    exact hsum ▸ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [← hbneg, ofBasis_neg, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    have hmem (i) := X_zpow_neg_sum_max_intDegree_mul_mem (fun j' i' ↦ b.repr (bneg j') i') j i
    have hsum : bneg j =
        ∑ i, (⟨(RatFunc.X : RatFunc F) ^ (-N) * b.repr (bneg j) i, hmem i⟩ :
          (inftyValuation F).valuationSubring) • (((RatFunc.X : RatFunc F) ^ N) • b i) := by
      conv_lhs => rw [← b.sum_repr (bneg j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_inftyValuationSubring_smul]; dsimp only
      rw [mul_comm _ (b.repr (bneg j) i), mul_assoc,
        ← zpow_add₀ (RatFunc.X_ne_zero (K := F)), neg_add_cancel, zpow_zero, mul_one]
    exact hsum ▸ Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end RatFunc.ProjectiveLatticePair

end DiagonalModelBases

section DiagonalModelAndFiniteness

open scoped Polynomial

namespace RatFunc.ProjectiveLatticePair

variable {F V : Type*} [Field F] [DecidableEq (RatFunc F)]
  [AddCommGroup V] [Module F V] [Module F[X] V] [Module (RatFunc F) V]
  [IsScalarTower F F[X] V] [IsScalarTower F (RatFunc F) V]

/-- For $p \in F[X]$ and $d \in \mathbb{Z}$, $X^{-d} p \in \mathcal{O}_\infty$ iff
$p \in F[X]_{< \max(0, d + 1)}$. -/
lemma polynomial_mem_inftySubring_iff_mem_degreeLT (p : F[X]) (d : ℤ) :
    ((RatFunc.X : RatFunc F) ^ (-d)) * algebraMap F[X] (RatFunc F) p ∈
      (inftyValuation F).valuationSubring ↔ p ∈ Polynomial.degreeLT F (d + 1).toNat := by
  rw [mem_inftySubring_iff, Polynomial.mem_degreeLT]
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · have hprf : algebraMap F[X] (RatFunc F) p ≠ 0 := RatFunc.algebraMap_ne_zero hp
    rw [intDegree_mul (zpow_ne_zero (-d) (RatFunc.X_ne_zero (K := F))) hprf, intDegree_X_zpow,
      intDegree_polynomial, Polynomial.degree_eq_natDegree hp, Nat.cast_lt]; omega

section WithTower

variable [IsScalarTower F[X] (RatFunc F) V]

/-- Canonical $F$-linear map from $\prod_i F[X]_{< \max(0, m + k_i + 1)}$ into
$H^0(\mathcal{O}_b(k), m)$. -/
noncomputable def ofBasisGlobalSectionOfPi {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) (m : ℤ) :
    (∀ i : ι, Polynomial.degreeLT F (m + k i + 1).toNat) →ₗ[F]
      (ofBasis (F := F) b k).globalSection m where
  toFun f := ⟨∑ i : ι, (algebraMap F[X] (RatFunc F) (f i : F[X])) • b i, by
    rw [mem_globalSection_iff, mem_ofBasis_pos_iff, mem_ofBasis_neg_iff]
    refine ⟨fun i ↦ ⟨(f i : F[X]), b.repr_finset_sum_smul _ i⟩, fun i ↦ ?_⟩
    rw [map_smul, smul_apply, b.repr_finset_sum_smul, smul_eq_mul, ← mul_assoc,
      ← zpow_add₀ (RatFunc.X_ne_zero (K := F))]
    have heq : -k i + -m = -(m + k i) := by omega
    exact (heq ▸ (polynomial_mem_inftySubring_iff_mem_degreeLT _ _).mpr (f i).property)⟩
  map_add' f g := Subtype.ext <| by
    simp only [Submodule.coe_add, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Pi.add_apply, Submodule.coe_add, map_add, add_smul]
  map_smul' c f := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Pi.smul_apply, SetLike.val_smul, Algebra.smul_def, map_mul, mul_smul,
        ← IsScalarTower.algebraMap_apply F F[X] (RatFunc F), IsScalarTower.algebraMap_smul]

/-- Underlying vector value of `ofBasisGlobalSectionOfPi` as the $b$-linear combination of the
polynomial coordinates. -/
@[simp, grind =]
lemma coe_ofBasisGlobalSectionOfPi_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) (m : ℤ)
    (f : ∀ i : ι, Polynomial.degreeLT F (m + k i + 1).toNat) :
    ((ofBasisGlobalSectionOfPi b k m f : (ofBasis (F := F) b k).globalSection m) : V) =
      ∑ i : ι, (algebraMap F[X] (RatFunc F) (f i : F[X])) • b i := rfl

/-- Canonical $F$-linear isomorphism between $H^0(\mathcal{O}_b(k), m)$ and
$\prod_i F[X]_{< \max(0, m + k_i + 1)}$. -/
noncomputable def ofBasisGlobalSectionEquiv {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) (m : ℤ) :
    (ofBasis (F := F) b k).globalSection m ≃ₗ[F]
      (∀ i : ι, Polynomial.degreeLT F (m + k i + 1).toNat) :=
  LinearEquiv.symm <| LinearEquiv.ofBijective (ofBasisGlobalSectionOfPi b k m)
    ⟨fun f g hfg ↦ funext fun i ↦ Subtype.ext <| IsFractionRing.injective F[X] (RatFunc F) <| by
      simpa only [coe_ofBasisGlobalSectionOfPi_apply, b.repr_finset_sum_smul] using
        congr_arg (fun x : V ↦ b.repr x i) (congr_arg Subtype.val hfg),
     fun ⟨v, hv⟩ ↦ by
      rw [mem_globalSection_iff, mem_ofBasis_pos_iff, mem_ofBasis_neg_iff] at hv
      choose p hp using hv.1
      refine ⟨fun i ↦ ⟨p i, ?_⟩, Subtype.ext ?_⟩
      · rw [← polynomial_mem_inftySubring_iff_mem_degreeLT]
        have hneg := hv.2 i
        rw [map_smul, smul_apply, hp i, smul_eq_mul, ← mul_assoc,
          ← zpow_add₀ (RatFunc.X_ne_zero (K := F))] at hneg
        have heq : -k i + -m = -(m + k i) := by omega
        rwa [heq] at hneg
      · simp only [coe_ofBasisGlobalSectionOfPi_apply]
        conv_rhs => rw [← b.sum_repr v]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hp i]⟩

/-- Underlying vector value of `(ofBasisGlobalSectionEquiv b k m).symm` as the $b$-linear
combination of the polynomial coordinates. -/
@[simp, grind =]
lemma coe_ofBasisGlobalSectionEquiv_symm_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) (m : ℤ)
    (f : ∀ i : ι, Polynomial.degreeLT F (m + k i + 1).toNat) :
    (((ofBasisGlobalSectionEquiv b k m).symm f : (ofBasis (F := F) b k).globalSection m) : V) =
      ∑ i : ι, (algebraMap F[X] (RatFunc F) (f i : F[X])) • b i := rfl

/-- For any $x \in H^0(\mathcal{O}_b(k), m)$, the $i$-th polynomial coordinate of its image under
`ofBasisGlobalSectionEquiv` maps in $F(X)$ to the $i$-th basis coordinate of $x$. -/
@[simp, grind =]
lemma coe_ofBasisGlobalSectionEquiv_apply {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) (m : ℤ)
    (x : (ofBasis (F := F) b k).globalSection m) (i : ι) :
    algebraMap F[X] (RatFunc F) ((ofBasisGlobalSectionEquiv b k m x i :
      Polynomial.degreeLT F (m + k i + 1).toNat) : F[X]) = b.repr (x : V) i := by
  simpa only [coe_ofBasisGlobalSectionEquiv_symm_apply, b.repr_finset_sum_smul] using
    congr_arg (fun v : V ↦ b.repr v i)
      (congr_arg Subtype.val ((ofBasisGlobalSectionEquiv b k m).symm_apply_apply x))

/-- Dimension formula $\dim_F H^0(\mathcal{O}_b(k), m) = \sum_i \max(0, m + k_i + 1)$. -/
theorem finrank_globalSection_ofBasis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc F) V) (k : ι → ℤ) (m : ℤ) :
    (Module.finrank F ((ofBasis (F := F) b k).globalSection m) : ℤ) =
      ∑ i : ι, max (0 : ℤ) (m + k i + 1) := by
  classical
  have (i : ι) : FiniteDimensional F (Polynomial.degreeLT F (m + k i + 1).toNat) :=
    finiteDimensional_degreeLT (m + k i + 1).toNat
  rw [LinearEquiv.finrank_eq (ofBasisGlobalSectionEquiv b k m), Module.finrank_pi_fintype,
    Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv F (m + k i + 1).toNat),
    Module.finrank_fin_fun]; omega

/-- Dimension formula
$\dim_F H^0(\mathcal{O}_b^{\mathrm{triv}}, m) = |\iota| \cdot \max(0, m + 1)$. -/
theorem finrank_globalSection_trivial {ι : Type*} [Fintype ι]
    (b : Module.Basis ι (RatFunc F) V) (m : ℤ) :
    (Module.finrank F ((trivial (F := F) b).globalSection m) : ℤ) =
      ∑ _ : ι, max (0 : ℤ) (m + 1) := by
  rw [globalSection_trivial_eq_ofBasis, finrank_globalSection_ofBasis]; simp

/-- For any full-rank projective lattice pair $L$ in $V$ and $m \in \mathbb{Z}$, $H^0(L, m)$ is
finite-dimensional over $F$. -/
theorem IsFullLattice.finiteDimensional_globalSection
    {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) (m : ℤ) :
    FiniteDimensional F (L.globalSection m) := by
  classical
  obtain ⟨b, _, c, _, hle⟩ := hL.exists_ofBasis_le_and_le
  have (_ : Fin (Module.finrank (RatFunc F) V)) :
      FiniteDimensional F (Polynomial.degreeLT F (m + c + 1).toNat) :=
    finiteDimensional_degreeLT (m + c + 1).toNat
  have : FiniteDimensional F ((ofBasis (F := F) b (fun _ ↦ c)).globalSection m) :=
    FiniteDimensional.of_injective (ofBasisGlobalSectionEquiv b (fun _ ↦ c) m).toLinearMap
      (ofBasisGlobalSectionEquiv b (fun _ ↦ c) m).injective
  exact FiniteDimensional.of_injective (Submodule.inclusion (globalSection_mono_left hle m))
    (Submodule.inclusion_injective (globalSection_mono_left hle m))

/-- For any full-rank projective lattice pair $L$ in $V$, there exists $m_0 \in \mathbb{Z}$ such
that $H^0(L, m) = 0$ for all $m \le m_0$. -/
theorem IsFullLattice.exists_globalSection_eq_bot
    {L : ProjectiveLatticePair F V} (hL : L.IsFullLattice) :
    ∃ m₀ : ℤ, ∀ m ≤ m₀, L.globalSection m = ⊥ := by
  obtain ⟨b, _, c, _, hle⟩ := hL.exists_ofBasis_le_and_le
  refine ⟨-c - 1, fun m hm ↦ eq_bot_iff.mpr <|
    (globalSection_mono_right L hm).trans ((globalSection_mono_left hle (-c - 1)).trans ?_)⟩
  intro v hv; rw [Submodule.mem_bot]
  let e := ofBasisGlobalSectionEquiv b (fun _ ↦ c) (-c - 1)
  have hzero : e ⟨v, hv⟩ = 0 := funext fun i ↦ Subtype.ext <| by
    let p : F[X] := (e ⟨v, hv⟩ i : F[X])
    have hmem : p.degree < ↑((-c - 1 + c + 1).toNat) :=
      Polynomial.mem_degreeLT.mp (e ⟨v, hv⟩ i).property
    have h0 : (-c - 1 + c + 1).toNat = 0 := by omega
    rw [h0, Nat.cast_zero] at hmem
    by_contra hp; exact not_le_of_gt hmem (Polynomial.zero_le_degree_iff.mpr hp)
  exact congr_arg Subtype.val (e.injective (hzero.trans e.map_zero.symm))

end WithTower

end RatFunc.ProjectiveLatticePair

end DiagonalModelAndFiniteness
