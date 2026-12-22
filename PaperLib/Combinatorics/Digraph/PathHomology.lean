module

public import PaperLib.Combinatorics.Digraph.PathComplex
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# Allowed Chains, $\partial$-Invariant Chains, and GLMY Path Homology

This module develops the chain-level and homological theory of Grigor'yan–Lin–Muranov–Yau
(GLMY) path complexes and loopless digraphs under standard Lean axioms:

1. **Allowed submodules $\mathcal{A}_p(P; R)$**: `PathComplex.allowedSubmodule`, span identity
   `allowedSubmodule_eq_span`, coordinate equivalence `allowedSubmoduleEquivFinsupp`, canonical
   free basis `allowedBasis`, and finite-vertex rank formula `finrank_allowedSubmodule`.
2. **$\partial$-invariant chains $\Omega_p(P; R)$ and restricted differential**:
   `invariantSubmodule` ($\Omega_0 = \mathcal{A}_0$, $\Omega_1 = \mathcal{A}_1$,
   $\partial\Omega_{p+1} \subseteq \Omega_p$), `invariantBoundary`, and $\partial^2 = 0$.
3. **GLMY chain complex and path homology**: `ℤ`-graded `chainComplex` in
   `ModuleCat.{max u v} R`, `pathHomology`, cycle-modulo-boundary linear isomorphisms
   `pathHomologyEquiv`, `pathHomologyZeroEquiv`, and `pathHomologySuccEquiv`, bijection and
   `Digraph.Iso` invariance, Noetherian finite generation, and `HasBoundedInvariant`.
4. **Canonical Euclidean pairings, regular rank, and simplicial identities**: `pathStdPairing`,
   `pathInner`, `regPathInner`, orthogonal-complement characterizations of `irregularSubmodule` and
   `regularSubmodule`, finite-vertex dimension `finrank_regularPathSpace`, unsigned simplicial
   operators `simplicialFaceSucc` and `simplicialDegeneracy`, and the three simplicial identities.
5. **Three-vertex witnesses (`Fin 3`)**: `directedTwoPathFin3` ($\Omega_2 = 0 \subsetneq
   \mathcal{A}_2$) and `transitiveTriangleFin3` ($\dim_{\mathbb{R}} \Omega_2 = 1$).

## Literature references

- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Homotopy theory for digraphs*, Pure Appl. Math.
  Q. 10 (2014), no. 4, 619–674.
- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*, Comm. Anal.
  Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*, J. Math.
  Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.PathComplex.allowedSubmodule`, `PathHomology.PathComplex.allowedBasis`,
  `PathHomology.PathComplex.finrank_allowedSubmodule`
- `PathHomology.PathComplex.invariantSubmodule`,
  `PathHomology.PathComplex.invariantBoundary`,
  `PathHomology.PathComplex.invariantBoundary_comp_invariantBoundary`
- `PathHomology.PathComplex.chainComplex`, `PathHomology.PathComplex.pathHomology`,
  `PathHomology.PathComplex.pathHomologyEquiv`, `PathHomology.PathComplex.HasBoundedInvariant`
- `Digraph.Iso.invariantSubmoduleEquiv`, `Digraph.Iso.chainComplexIso`,
  `Digraph.Iso.pathHomologyEquiv`
- `PathHomology.pathStdPairing`, `PathHomology.pathInner`, `PathHomology.regPathInner`,
  `PathHomology.card_regularPath`, `PathHomology.finrank_regularPathSpace`,
  `PathHomology.simplicialFaceSucc`, `PathHomology.simplicialDegeneracy`
- `PathHomology.directedTwoPathFin3`, `PathHomology.transitiveTriangleFin3`,
  `PathHomology.invariantSubmodule_two_directedTwoPathFin3_lt`,
  `PathHomology.finrank_invariantSubmodule_two_transitiveTriangleFin3`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory

universe u v w

namespace PathHomology
namespace PathComplex
section Homology
variable {V : Type v} {W : Type w}

/-- Submodule $\mathcal{A}_p(P; R) \subseteq \mathcal{R}_p(V; R)$ supported on `P.allowed p`. -/
def allowedSubmodule (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    Submodule R (RegularPathSpace R V p) where
  carrier := {v | ∀ γ ∉ P.allowed p, v γ = 0}
  zero_mem' _ _ := rfl
  add_mem' ha hb γ hγ := by simp [ha γ hγ, hb γ hγ]
  smul_mem' c _ ha γ hγ := by simp [ha γ hγ]

@[simp, grind =] theorem mem_allowedSubmodule_iff (P : PathComplex V) {R : Type*} [CommRing R]
    {p : ℕ} {v : RegularPathSpace R V p} :
    v ∈ P.allowedSubmodule R p ↔ ∀ γ ∉ P.allowed p, v γ = 0 := by rfl

/-- The basis element of an allowed regular `p`-path lies in `P.allowedSubmodule R p`. -/
theorem regBasisElem_mem_allowedSubmodule (P : PathComplex V) {R : Type*} [CommRing R] {p : ℕ}
    {γ : RegularPath V p} (hγ : γ ∈ P.allowed p) :
    regBasisElem R γ ∈ P.allowedSubmodule R p :=
  fun _ hδ ↦ regBasisElem_of_ne fun heq ↦ hδ (heq ▸ hγ)

/-- `P.allowedSubmodule R p` equals the `R`-span of `{regBasisElem R γ | γ ∈ P.allowed p}`. -/
theorem allowedSubmodule_eq_span (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    P.allowedSubmodule R p = Submodule.span R (regBasisElem R '' P.allowed p) := by
  refine le_antisymm (fun v hv ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [← Finsupp.sum_single v]
    refine Submodule.sum_mem _ fun γ hγ ↦ ?_
    have hall : γ ∈ P.allowed p := by
      by_contra hnot; exact (Finsupp.mem_support_iff.mp hγ) (hv γ hnot)
    have hsingle : Finsupp.single γ (v γ) = v γ • regBasisElem R γ := by
      ext δ; simp [regBasisElem_def]
    rw [hsingle]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨γ, hall, rfl⟩)
  · rintro _ ⟨γ, hγ, rfl⟩; exact P.regBasisElem_mem_allowedSubmodule hγ

/-- Coordinate linear isomorphism `P.allowedSubmodule R p ≃ₗ[R] (P.allowed p →₀ R)`. -/
noncomputable def allowedSubmoduleEquivFinsupp (P : PathComplex V) (R : Type u) [CommRing R]
    (p : ℕ) : P.allowedSubmodule R p ≃ₗ[R] (P.allowed p →₀ R) :=
  let toL : P.allowedSubmodule R p →ₗ[R] (P.allowed p →₀ R) :=
    (Finsupp.lcomapDomain Subtype.val Subtype.val_injective).comp (P.allowedSubmodule R p).subtype
  let invL : (P.allowed p →₀ R) →ₗ[R] P.allowedSubmodule R p :=
    Finsupp.linearCombination R fun γ : P.allowed p ↦
      ⟨regBasisElem R γ.val, P.regBasisElem_mem_allowedSubmodule γ.property⟩
  have hsingle : ∀ γ : P.allowed p,
      toL ⟨regBasisElem R γ.val, P.regBasisElem_mem_allowedSubmodule γ.property⟩ =
        Finsupp.single γ 1 := fun γ ↦ by
    ext b; change regBasisElem R γ.val b.val = Finsupp.single γ 1 b
    by_cases h : γ = b
    · subst h; simp
    · have hne : γ.val ≠ b.val := fun heq ↦ h (Subtype.ext heq)
      simp [regBasisElem_of_ne hne, Finsupp.single_eq_of_ne (Ne.symm h)]
  have hright : ∀ f : P.allowed p →₀ R, toL (invL f) = f := fun f ↦ by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | single γ c =>
      have hs : Finsupp.single γ c = c • Finsupp.single γ (1 : R) := by ext; simp
      rw [hs, map_smul, map_smul]; dsimp only [invL]
      rw [Finsupp.linearCombination_single, one_smul, hsingle]
  have hleft : ∀ v : P.allowedSubmodule R p, invL (toL v) = v := by
    have hspan : ∀ x ∈ P.allowedSubmodule R p,
        ∀ hx : x ∈ P.allowedSubmodule R p, invL (toL ⟨x, hx⟩) = ⟨x, hx⟩ := by
      intro x hx_mem; rw [P.allowedSubmodule_eq_span R p] at hx_mem
      refine Submodule.span_induction (p := fun x _ ↦
        ∀ hx : x ∈ P.allowedSubmodule R p,
          invL (toL ⟨x, hx⟩) = ⟨x, hx⟩) ?_ ?_ ?_ ?_ hx_mem
      · rintro _ ⟨γ, hγ, rfl⟩ hx
        have hsub : (⟨regBasisElem R γ, hx⟩ : P.allowedSubmodule R p) =
            ⟨regBasisElem R (⟨γ, hγ⟩ : P.allowed p).val,
              P.regBasisElem_mem_allowedSubmodule hγ⟩ := rfl
        rw [hsub, hsingle ⟨γ, hγ⟩]; dsimp only [invL]
        rw [Finsupp.linearCombination_single, one_smul]
      · intro hx; have h0 : (⟨0, hx⟩ : P.allowedSubmodule R p) = 0 := rfl
        rw [h0, map_zero, map_zero]
      · intro x y _ _ ihx ihy hxy
        have hadd : (⟨x + y, hxy⟩ : P.allowedSubmodule R p) =
            ⟨x, by rw [← P.allowedSubmodule_eq_span R p] at *; assumption⟩ +
              ⟨y, by rw [← P.allowedSubmodule_eq_span R p] at *; assumption⟩ := rfl
        rw [hadd, map_add, map_add, ihx, ihy]
      · intro c x _ ih hcx
        have hsmul : (⟨c • x, hcx⟩ : P.allowedSubmodule R p) =
            c • ⟨x, by rw [← P.allowedSubmodule_eq_span R p] at *; assumption⟩ := rfl
        rw [hsmul, map_smul, map_smul, ih]
    exact fun v ↦ hspan v.val v.property v.property
  { toL with invFun := invL, left_inv := hleft, right_inv := hright }

@[simp, grind =] theorem allowedSubmoduleEquivFinsupp_apply (P : PathComplex V) (R : Type u)
    [CommRing R] {p : ℕ} (v : P.allowedSubmodule R p) (γ : P.allowed p) :
    P.allowedSubmoduleEquivFinsupp R p v γ = v.val γ.val := by rfl

/-- Canonical `R`-basis of `P.allowedSubmodule R p` indexed by `P.allowed p`. -/
noncomputable def allowedBasis (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    Module.Basis (P.allowed p) R (P.allowedSubmodule R p) :=
  Module.Basis.ofRepr (P.allowedSubmoduleEquivFinsupp R p)

@[simp] theorem allowedBasis_coe_apply (P : PathComplex V) (R : Type u) [CommRing R] {p : ℕ}
    (γ : P.allowed p) :
    (P.allowedBasis R p γ : RegularPathSpace R V p) = regBasisElem R γ.val := by
  change ((Finsupp.linearCombination R fun α : P.allowed p ↦
    (⟨regBasisElem R α.val, P.regBasisElem_mem_allowedSubmodule α.property⟩ : P.allowedSubmodule R
        p))
      (Finsupp.single γ 1)).val = regBasisElem R γ.val; simp

/-- Over a ring satisfying `StrongRankCondition` and finite `V`, the `finrank` of
`P.allowedSubmodule R p` equals `Nat.card (P.allowed p)`. -/
@[simp] theorem finrank_allowedSubmodule {R : Type u} [CommRing R] [StrongRankCondition R]
    [Finite V] (P : PathComplex V) (p : ℕ) :
    Module.finrank R (P.allowedSubmodule R p) = Nat.card (P.allowed p) := by
  have : Finite (RegularPath V p) := Subtype.finite
  have : Fintype (P.allowed p) := Fintype.ofFinite (P.allowed p)
  rw [Module.finrank_eq_card_basis (P.allowedBasis R p), Nat.card_eq_fintype_card]

/-- $\partial$-invariant submodule $\Omega_p(P; R) \subseteq \mathcal{R}_p(V; R)$. -/
noncomputable def invariantSubmodule (P : PathComplex V) (R : Type*) [CommRing R] :
    (p : ℕ) → Submodule R (RegularPathSpace R V p)
  | 0 => P.allowedSubmodule R 0
  | p + 1 =>
    P.allowedSubmodule R (p + 1) ⊓ (P.allowedSubmodule R p).comap (regularBoundary R V p)

@[simp, grind =] theorem invariantSubmodule_zero (P : PathComplex V) (R : Type*) [CommRing R] :
    P.invariantSubmodule R 0 = P.allowedSubmodule R 0 := by rfl

theorem invariantSubmodule_succ (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    P.invariantSubmodule R (p + 1) = P.allowedSubmodule R (p + 1) ⊓
      (P.allowedSubmodule R p).comap (regularBoundary R V p) := by rfl

@[grind =] theorem mem_invariantSubmodule_succ (P : PathComplex V) {R : Type*} [CommRing R]
    {p : ℕ} {v : RegularPathSpace R V (p + 1)} :
    v ∈ P.invariantSubmodule R (p + 1) ↔
      v ∈ P.allowedSubmodule R (p + 1) ∧
        regularBoundary R V p v ∈ P.allowedSubmodule R p := by rfl

/-- Every $\partial$-invariant `p`-chain is an allowed `p`-chain. -/
theorem invariantSubmodule_le_allowedSubmodule (P : PathComplex V) (R : Type*) [CommRing R]
    (p : ℕ) : P.invariantSubmodule R p ≤ P.allowedSubmodule R p := by
  cases p with | zero => exact le_rfl | succ _ => exact inf_le_left

/-- In degree `1`, truncation closure yields $\Omega_1(P; R) = \mathcal{A}_1(P; R)$. -/
@[simp, grind =] theorem invariantSubmodule_one (P : PathComplex V) (R : Type*) [CommRing R] :
    P.invariantSubmodule R 1 = P.allowedSubmodule R 1 := by
  rw [invariantSubmodule_succ, inf_eq_left, allowedSubmodule_eq_span P R 1, Submodule.span_le]
  rintro _ ⟨γ, hγ, rfl⟩
  change regularBoundary R V 0 (regBasisElem R γ) ∈ P.allowedSubmodule R 0
  rw [regularBoundary_regBasisElem_zero]
  exact Submodule.sub_mem _
    (P.regBasisElem_mem_allowedSubmodule (P.dropFirst_mem hγ))
    (P.regBasisElem_mem_allowedSubmodule (P.dropLast_mem hγ))

/-- `regularBoundary` maps $\Omega_{p+1}(P; R)$ into $\Omega_p(P; R)$. -/
theorem regularBoundary_mem_invariantSubmodule (P : PathComplex V) {R : Type*} [CommRing R]
    {p : ℕ} {v : RegularPathSpace R V (p + 1)} (hv : v ∈ P.invariantSubmodule R (p + 1)) :
    regularBoundary R V p v ∈ P.invariantSubmodule R p := by
  cases p with
  | zero => exact (P.mem_invariantSubmodule_succ.mp hv).2
  | succ _ =>
    rw [mem_invariantSubmodule_succ]
    exact ⟨(P.mem_invariantSubmodule_succ.mp hv).2,
      by rw [regularBoundary_regularBoundary]; exact Submodule.zero_mem _⟩

/-- Restricted GLMY differential $\partial : \Omega_{p+1}(P; R) \to \Omega_p(P; R)$. -/
noncomputable def invariantBoundary (P : PathComplex V) (R : Type*) [CommRing R] (p : ℕ) :
    P.invariantSubmodule R (p + 1) →ₗ[R] P.invariantSubmodule R p :=
  ((regularBoundary R V p).domRestrict (P.invariantSubmodule R (p + 1))).codRestrict
    (P.invariantSubmodule R p) fun v ↦ P.regularBoundary_mem_invariantSubmodule v.property

@[simp, grind =] theorem invariantBoundary_coe (P : PathComplex V) (R : Type*) [CommRing R]
    {p : ℕ} (v : P.invariantSubmodule R (p + 1)) :
    (P.invariantBoundary R p v : RegularPathSpace R V p) = regularBoundary R V p v.val := by rfl

/-- The restricted differential on $\Omega_*(P; R)$ satisfies $\partial^2 = 0$. -/
@[simp] theorem invariantBoundary_comp_invariantBoundary (P : PathComplex V) (R : Type*)
    [CommRing R] (p : ℕ) :
    (P.invariantBoundary R p).comp (P.invariantBoundary R (p + 1)) = 0 := by
  ext v : 1; apply Subtype.ext; simp

@[simp] theorem invariantBoundary_invariantBoundary (P : PathComplex V) {R : Type*} [CommRing R]
    {p : ℕ} (v : P.invariantSubmodule R (p + 2)) :
    P.invariantBoundary R p (P.invariantBoundary R (p + 1) v) = 0 :=
  LinearMap.congr_fun (P.invariantBoundary_comp_invariantBoundary R p) v

/-- Graded objects of `P.chainComplex R`, concentrated in nonnegative degrees. -/
@[expose] noncomputable def chainComplexX (P : PathComplex V) (R : Type u) [CommRing R] :
    ℤ → ModuleCat.{max u v} R
  | Int.ofNat p => ModuleCat.of R (P.invariantSubmodule R p)
  | Int.negSucc _ => ModuleCat.of R (⊥ : Submodule R (RegularPathSpace R V 0))

/-- Differentials of `P.chainComplex R`. -/
noncomputable def chainComplexD (P : PathComplex V) (R : Type u) [CommRing R] :
    ∀ i j : ℤ, P.chainComplexX R i ⟶ P.chainComplexX R j
  | Int.ofNat (p + 1), Int.ofNat q =>
    if h : q = p then ModuleCat.ofHom (P.invariantBoundary R p) ≫ eqToHom (by subst h; rfl) else 0
  | _, _ => 0

/-- `ℤ`-graded GLMY chain complex $\Omega_\bullet(P; R)$ in `ModuleCat.{max u v} R`. -/
@[expose] noncomputable def chainComplex (P : PathComplex V) (R : Type u) [CommRing R] :
    ChainComplex (ModuleCat.{max u v} R) ℤ where
  X := P.chainComplexX R
  d := P.chainComplexD R
  shape i j hij := by
    cases i with
    | negSucc _ => rfl
    | ofNat p =>
      cases p with
      | zero => rfl
      | succ p =>
        cases j with
        | negSucc _ => rfl
        | ofNat q =>
          change (if h : q = p then _ else 0) = 0
          split_ifs with h
          · exact absurd (by subst h; rfl) hij
          · rfl
  d_comp_d' i j k _ _ := by
    rcases i with (_ | p) | _
    · exact Limits.zero_comp
    · rcases j with (_ | q) | _
      · exact Limits.comp_zero
      · rcases k with r | _
        · change (if h₁ : q + 1 = p then _ else 0) ≫ (if h₂ : r = q then _ else 0) = 0
          split_ifs with h₁ h₂ h₂
          · subst h₁ h₂
            change (ModuleCat.ofHom (P.invariantBoundary R (r + 1)) ≫ 𝟙 _) ≫
              (ModuleCat.ofHom (P.invariantBoundary R r) ≫ 𝟙 _) = 0
            rw [Category.comp_id, Category.comp_id, ← ModuleCat.ofHom_comp,
              P.invariantBoundary_comp_invariantBoundary R r, ModuleCat.ofHom_zero]
          · exact Limits.comp_zero
          · exact Limits.zero_comp
          · exact Limits.zero_comp
        · exact Limits.comp_zero
      · exact Limits.comp_zero
    · exact Limits.zero_comp

/-- In nonnegative degree `p : ℕ`, `(P.chainComplex R).X p` is `P.invariantSubmodule R p`. -/
@[simp] theorem chainComplex_X_ofNat (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    (P.chainComplex R).X (p : ℤ) = ModuleCat.of R (P.invariantSubmodule R p) := by rfl

/-- In strictly negative degrees `i < 0`, `(P.chainComplex R).X i` is a subsingleton. -/
theorem subsingleton_chainComplex_X_of_lt_zero (P : PathComplex V) (R : Type u) [CommRing R]
    {i : ℤ} (hi : i < 0) : Subsingleton ((P.chainComplex R).X i) := by
  cases i with
  | ofNat p => exact absurd hi (Int.not_lt.mpr (Int.natCast_nonneg p))
  | negSucc _ =>
    exact inferInstanceAs (Subsingleton (⊥ : Submodule R (RegularPathSpace R V 0)))

/-- Definitional linear equivalence
`(P.chainComplex R).X (p : ℤ) ≃ₗ[R] P.invariantSubmodule R p`. -/
@[expose] noncomputable def chainComplexXEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (p : ℕ) : ((P.chainComplex R).X (p : ℤ)) ≃ₗ[R] P.invariantSubmodule R p :=
  LinearEquiv.refl R (P.invariantSubmodule R p)

/-- Differential of `P.chainComplex R` from degree `p + 1` to degree `p`. -/
@[simp] theorem chainComplex_d_succ (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    (P.chainComplex R).d ((p : ℤ) + 1) (p : ℤ) =
      ModuleCat.ofHom (P.invariantBoundary R p) := by
  ext v
  change (P.chainComplexD R (Int.ofNat (p + 1)) (Int.ofNat p)) v = P.invariantBoundary R p v
  simp only [chainComplexD, ↓reduceDIte]
  rfl

/-- Differential of `P.chainComplex R` from degree `0` to degree `-1` is zero. -/
@[simp] theorem chainComplex_d_zero_negOne (P : PathComplex V) (R : Type u) [CommRing R] :
    (P.chainComplex R).d (0 : ℤ) (-1 : ℤ) = 0 := by rfl

/-- Outgoing differential from $\Omega_p(P; R)$ into $\mathcal{R}_{p-1}(V; R)$. -/
noncomputable def invariantBoundaryPrev (P : PathComplex V) (R : Type u) [CommRing R] :
    (p : ℕ) → P.invariantSubmodule R p →ₗ[R] RegularPathSpace R V (p - 1)
  | 0 => 0
  | p + 1 => (P.invariantSubmodule R p).subtype.comp (P.invariantBoundary R p)

@[simp] theorem ker_invariantBoundaryPrev_zero (P : PathComplex V) (R : Type u) [CommRing R] :
    LinearMap.ker (P.invariantBoundaryPrev R 0) = ⊤ := LinearMap.ker_zero

@[simp] theorem ker_invariantBoundaryPrev_succ (P : PathComplex V) (R : Type u) [CommRing R]
    (p : ℕ) : LinearMap.ker (P.invariantBoundaryPrev R (p + 1)) =
      LinearMap.ker (P.invariantBoundary R p) := by
  ext v; simp [invariantBoundaryPrev, Subtype.ext_iff]

/-- Map from $\Omega_{p+1}(P; R)$ into `p`-cycles of `P.invariantBoundaryPrev R p`. -/
noncomputable def invariantToCycles (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    P.invariantSubmodule R (p + 1) →ₗ[R] LinearMap.ker (P.invariantBoundaryPrev R p) :=
  (P.invariantBoundary R p).codRestrict (LinearMap.ker (P.invariantBoundaryPrev R p)) fun v ↦ by
    cases p with
    | zero => simp
    | succ m =>
      rw [ker_invariantBoundaryPrev_succ, LinearMap.mem_ker]
      exact P.invariantBoundary_invariantBoundary v

@[simp] theorem invariantToCycles_coe (P : PathComplex V) (R : Type u) [CommRing R] {p : ℕ}
    (v : P.invariantSubmodule R (p + 1)) :
    (P.invariantToCycles R p v : P.invariantSubmodule R p) = P.invariantBoundary R p v := by rfl

/-- The `p`-th GLMY path homology `R`-module $H_p(P; R) := H_p(\Omega_\bullet(P; R))$. -/
noncomputable def pathHomology (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    ModuleCat.{max u v} R := (P.chainComplex R).homology (p : ℤ)

theorem pathHomology_def (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    P.pathHomology R p = (P.chainComplex R).homology (p : ℤ) := by rfl

private noncomputable def scQuotientEquivOfEq {R : Type u} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {K₁ K₂ : Submodule R M} (hK : K₁ = K₂)
    {N : Type*} [AddCommGroup N] [Module R N] (f : N →ₗ[R] M)
    (hf₁ : ∀ x, f x ∈ K₁) (hf₂ : ∀ x, f x ∈ K₂) :
    (K₁ ⧸ LinearMap.range (f.codRestrict K₁ hf₁)) ≃ₗ[R]
      (K₂ ⧸ LinearMap.range (f.codRestrict K₂ hf₂)) :=
  Submodule.Quotient.equiv _ _ (LinearEquiv.ofEq K₁ K₂ hK) (by
    ext ⟨y, hy⟩; simp only [Submodule.mem_map, LinearMap.mem_range]; refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, ha⟩, heq⟩
      exact ⟨a, Subtype.ext ((congrArg Subtype.val ha).trans (congrArg Subtype.val heq))⟩
    · rintro ⟨a, ha⟩
      exact ⟨⟨f a, hf₁ a⟩, ⟨a, rfl⟩, Subtype.ext (congrArg Subtype.val ha)⟩)

/-- Explicit cycle-modulo-boundary linear isomorphism
$H_p(P; R) \simeq_R \ker(\partial_p) / \mathrm{im}(\partial_{p+1})$ for all `p : ℕ`. -/
noncomputable def pathHomologyEquiv (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    (P.pathHomology R p) ≃ₗ[R]
      (LinearMap.ker (P.invariantBoundaryPrev R p) ⧸ LinearMap.range (P.invariantToCycles R p)) :=
  let K := P.chainComplex R
  let n : ℤ := (p : ℤ); let m : ℤ := (p : ℤ) - 1; let q : ℤ := ((p + 1 : ℕ) : ℤ)
  have hm : (ComplexShape.down ℤ).next n = m := by simp [n, m]
  have hq : (ComplexShape.down ℤ).prev n = q := by simp [n, q]
  let Z := LinearMap.ker (P.invariantBoundaryPrev R p)
  let j : Z →ₗ[R] K.X n := Z.subtype
  have hd_iff : ∀ x : P.invariantSubmodule R p, K.d n m x = 0 ↔ x ∈ Z := fun x ↦ by
    cases p with
    | zero =>
      change (P.chainComplex R).d (0 : ℤ) (-1 : ℤ) x = 0 ↔
        x ∈ LinearMap.ker (P.invariantBoundaryPrev R 0)
      rw [P.chainComplex_d_zero_negOne R, P.ker_invariantBoundaryPrev_zero R]
      exact ⟨fun _ ↦ Submodule.mem_top, fun _ ↦ rfl⟩
    | succ k =>
      have hm_eq : (((k + 1 : ℕ) : ℤ) - 1) = (k : ℤ) := by omega
      change (P.chainComplex R).d ((k : ℤ) + 1) (((k + 1 : ℕ) : ℤ) - 1) x = 0 ↔
        x ∈ LinearMap.ker (P.invariantBoundaryPrev R (k + 1))
      rw [hm_eq, P.chainComplex_d_succ R k, P.ker_invariantBoundaryPrev_succ R k]; rfl
  have hj : ∀ z : Z, K.d n m (j z) = 0 := fun z ↦ (hd_iff z.val).mpr z.property
  have hsurj : Function.Surjective (K.moduleCatHomologyClass hm j hj) :=
    K.moduleCatHomologyClass_surjective hm j hj fun x hx ↦ ⟨⟨x, (hd_iff x).mp hx⟩, rfl⟩
  have hker : LinearMap.ker (K.moduleCatHomologyClass hm j hj) =
      LinearMap.range (P.invariantToCycles R p) := by
    ext z
    rw [LinearMap.mem_ker, K.moduleCatHomologyClass_eq_zero_iff hm j hj hq, LinearMap.mem_range]
    change (∃ y : P.invariantSubmodule R (p + 1),
      (P.chainComplex R).d ((p : ℤ) + 1) (p : ℤ) y = z.val) ↔
      ∃ y : P.invariantSubmodule R (p + 1), P.invariantToCycles R p y = z
    rw [P.chainComplex_d_succ R p]
    exact exists_congr fun y ↦ ⟨fun h ↦ Subtype.ext h, congrArg Subtype.val⟩
  ((K.moduleCatHomologyClass hm j hj).quotKerEquivOfSurjective hsurj).symm.trans
    (Submodule.quotEquivOfEq _ _ hker)

/-- Degree-`0` path homology linear isomorphism
$H_0(P; R) \simeq_R \Omega_0(P; R) / \mathrm{im}(\partial_1)$. -/
noncomputable def pathHomologyZeroEquiv (P : PathComplex V) (R : Type u) [CommRing R] :
    (P.pathHomology R 0) ≃ₗ[R]
      (P.invariantSubmodule R 0 ⧸ LinearMap.range (P.invariantBoundary R 0)) :=
  (P.pathHomologyEquiv R 0).trans <|
    Submodule.Quotient.equiv _ _ (LinearEquiv.ofTop _ (P.ker_invariantBoundaryPrev_zero R)) (by
      ext x; simp only [Submodule.mem_map, LinearMap.mem_range]
      exact ⟨by rintro ⟨_, ⟨a, rfl⟩, ha⟩; exact ⟨a, ha⟩,
        by rintro ⟨a, ha⟩; exact ⟨P.invariantToCycles R 0 a, ⟨a, rfl⟩, ha⟩⟩)

/-- `pathHomologyZeroEquiv` identifies `[v] ∈ Ω₀ / im ∂₁` with `[v]` under
`pathHomologyEquiv`. -/
theorem pathHomologyZeroEquiv_symm_mk (P : PathComplex V) (R : Type u) [CommRing R]
    (v : P.invariantSubmodule R 0) :
    (P.pathHomologyZeroEquiv R).symm (Submodule.Quotient.mk v) =
      (P.pathHomologyEquiv R 0).symm (Submodule.Quotient.mk ⟨v, by simp⟩) := by
  apply (P.pathHomologyZeroEquiv R).injective
  rw [LinearEquiv.apply_symm_apply, pathHomologyZeroEquiv, LinearEquiv.trans_apply,
    LinearEquiv.apply_symm_apply]
  rfl

/-- Positive-degree path homology linear isomorphism
$H_{p+1}(P; R) \simeq_R \ker(\partial_{p+1}) / \mathrm{im}(\partial_{p+2})$. -/
noncomputable def pathHomologySuccEquiv (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ) :
    (P.pathHomology R (p + 1)) ≃ₗ[R]
      (LinearMap.ker (P.invariantBoundary R p) ⧸
        LinearMap.range ((P.invariantBoundary R (p + 1)).codRestrict
          (LinearMap.ker (P.invariantBoundary R p)) fun v ↦
            P.invariantBoundary_invariantBoundary v)) :=
  (P.pathHomologyEquiv R (p + 1)).trans <|
    scQuotientEquivOfEq (P.ker_invariantBoundaryPrev_succ R p) (P.invariantBoundary R (p + 1)) _ _

/-- `pathHomologySuccEquiv` identifies a cycle quotient class `[v]` in degree `p + 1` with the
corresponding cycle quotient class under `pathHomologyEquiv`. -/
theorem pathHomologySuccEquiv_symm_mk (P : PathComplex V) (R : Type u) [CommRing R] (p : ℕ)
    (v : LinearMap.ker (P.invariantBoundary R p)) :
    (P.pathHomologySuccEquiv R p).symm (Submodule.Quotient.mk v) =
      (P.pathHomologyEquiv R (p + 1)).symm (Submodule.Quotient.mk
        ⟨v.val, (P.ker_invariantBoundaryPrev_succ R p).symm ▸ v.property⟩) := by
  apply (P.pathHomologySuccEquiv R p).injective
  rw [LinearEquiv.apply_symm_apply]
  change Submodule.Quotient.mk v = scQuotientEquivOfEq _ _ _ _
    ((P.pathHomologyEquiv R (p + 1)) ((P.pathHomologyEquiv R (p + 1)).symm _))
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- Linear equivalence on `invariantSubmodule` induced by `e : V ≃ W`. -/
noncomputable def invariantSubmoduleMapEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) (p : ℕ) :
    P.invariantSubmodule R p ≃ₗ[R] (P.mapEquiv e).invariantSubmodule R p :=
  (RegularPathSpace.mapEquiv R e p).submoduleMap (P.invariantSubmodule R p) |>.trans <|
    LinearEquiv.ofEq _ _ <| by
      ext w
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      refine ⟨?_, fun hw ↦ ⟨(RegularPathSpace.mapEquiv R e p).symm w, ?_,
        (RegularPathSpace.mapEquiv R e p).apply_symm_apply w⟩⟩
      · rintro ⟨v, hv, rfl⟩
        cases p with
        | zero =>
          rw [invariantSubmodule_zero, mem_allowedSubmodule_iff] at hv ⊢
          intro γ hγ; rw [RegularPathSpace.mapEquiv_apply]
          exact hv _ (mt (mem_mapEquiv_allowed e P).mpr hγ)
        | succ m =>
          rw [mem_invariantSubmodule_succ] at hv ⊢
          refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
          · rw [RegularPathSpace.mapEquiv_apply]
            exact hv.1 _ (mt (mem_mapEquiv_allowed e P).mpr hγ)
          · rw [regularBoundary_mapEquiv, RegularPathSpace.mapEquiv_apply]
            exact hv.2 _ (mt (mem_mapEquiv_allowed e P).mpr hγ)
      · rw [RegularPathSpace.mapEquiv_symm]
        cases p with
        | zero =>
          rw [invariantSubmodule_zero, mem_allowedSubmodule_iff] at hw ⊢
          intro γ hγ; rw [RegularPathSpace.mapEquiv_apply]
          exact hw _ fun hm ↦ hγ (by simpa using (mem_mapEquiv_allowed e P).mp hm)
        | succ m =>
          rw [mem_invariantSubmodule_succ] at hw ⊢
          refine ⟨fun γ hγ ↦ ?_, fun γ hγ ↦ ?_⟩
          · rw [RegularPathSpace.mapEquiv_apply]
            exact hw.1 _ fun hm ↦ hγ (by simpa using (mem_mapEquiv_allowed e P).mp hm)
          · rw [regularBoundary_mapEquiv, RegularPathSpace.mapEquiv_apply]
            exact hw.2 _ fun hm ↦ hγ (by simpa using (mem_mapEquiv_allowed e P).mp hm)

@[simp] theorem invariantSubmoduleMapEquiv_coe (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) {p : ℕ} (v : P.invariantSubmodule R p) :
    (P.invariantSubmoduleMapEquiv R e p v : RegularPathSpace R W p) =
      RegularPathSpace.mapEquiv R e p v.val := by rfl

/-- `invariantSubmoduleMapEquiv` commutes with `invariantBoundary`. -/
theorem invariantBoundary_invariantSubmoduleMapEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) (p : ℕ) (v : P.invariantSubmodule R (p + 1)) :
    (P.mapEquiv e).invariantBoundary R p (P.invariantSubmoduleMapEquiv R e (p + 1) v) =
      P.invariantSubmoduleMapEquiv R e p (P.invariantBoundary R p v) := by
  apply Subtype.ext
  rw [invariantBoundary_coe, invariantSubmoduleMapEquiv_coe, invariantSubmoduleMapEquiv_coe,
    invariantBoundary_coe, regularBoundary_mapEquiv]

/-- Isomorphism of `ℤ`-graded GLMY chain complexes induced by a vertex equivalence `e : V ≃ V'`
in the same universe. -/
noncomputable def chainComplexMapIso {V' : Type v} (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ V') : P.chainComplex R ≅ (P.mapEquiv e).chainComplex R :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ match i with
      | Int.ofNat p => (P.invariantSubmoduleMapEquiv R e p).toModuleIso
      | Int.negSucc _ =>
        ((RegularPathSpace.mapEquiv R e 0).submoduleMap ⊥ |>.trans
          (LinearEquiv.ofEq _ _ (Submodule.map_bot _))).toModuleIso)
    (fun i j hij ↦ by
      cases i with
      | negSucc _ =>
        dsimp only [chainComplex, chainComplexD]; rw [Limits.comp_zero, Limits.zero_comp]
      | ofNat p =>
        cases p with
        | zero =>
          dsimp only [chainComplex, chainComplexD]; rw [Limits.comp_zero, Limits.zero_comp]
        | succ p =>
          cases j with
          | negSucc _ =>
            dsimp only [chainComplex, chainComplexD]; rw [Limits.comp_zero, Limits.zero_comp]
          | ofNat q =>
            have hqp : q = p := by
              have hij' : (q : ℤ) + 1 = ((p + 1 : ℕ) : ℤ) := hij
              omega
            subst hqp
            change (P.invariantSubmoduleMapEquiv R e (q + 1)).toModuleIso.hom ≫
                ((P.mapEquiv e).chainComplex R).d ((q : ℤ) + 1) (q : ℤ) =
              (P.chainComplex R).d ((q : ℤ) + 1) (q : ℤ) ≫
                (P.invariantSubmoduleMapEquiv R e q).toModuleIso.hom
            rw [(P.mapEquiv e).chainComplex_d_succ R q, P.chainComplex_d_succ R q]
            ext v
            exact P.invariantBoundary_invariantSubmoduleMapEquiv R e q v)

/-- On non-negative degree `p`, `chainComplexMapIso` acts as `invariantSubmoduleMapEquiv`. -/
@[simp] theorem chainComplexMapIso_hom_f_ofNat {V' : Type v} (P : PathComplex V) (R : Type u)
    [CommRing R] (e : V ≃ V') (p : ℕ) (v : P.invariantSubmodule R p) :
    ((P.chainComplexMapIso R e).hom.f (p : ℤ)) v =
      P.invariantSubmoduleMapEquiv R e p v := by
  dsimp only [chainComplexMapIso, HomologicalComplex.Hom.isoOfComponents_hom_f]
  rfl

/-- Linear equivalence on `pathHomology` induced by `e : V ≃ W`. -/
noncomputable def pathHomologyMapEquiv (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) (p : ℕ) :
    (P.pathHomology R p) ≃ₗ[R] ((P.mapEquiv e).pathHomology R p) := by
  have hker : ∀ v : P.invariantSubmodule R p,
      P.invariantSubmoduleMapEquiv R e p v ∈
        LinearMap.ker ((P.mapEquiv e).invariantBoundaryPrev R p) ↔
      v ∈ LinearMap.ker (P.invariantBoundaryPrev R p) := fun v ↦ by
    cases p with
    | zero => simp
    | succ m =>
      rw [ker_invariantBoundaryPrev_succ, ker_invariantBoundaryPrev_succ, LinearMap.mem_ker,
        LinearMap.mem_ker, P.invariantBoundary_invariantSubmoduleMapEquiv R e m v,
        LinearEquiv.map_eq_zero_iff]
  let eKer : LinearMap.ker (P.invariantBoundaryPrev R p) ≃ₗ[R]
      LinearMap.ker ((P.mapEquiv e).invariantBoundaryPrev R p) :=
    ((P.invariantSubmoduleMapEquiv R e p).submoduleMap _).trans
      (LinearEquiv.ofEq _ _ (by
        ext w; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
        exact ⟨by rintro ⟨v, hv, rfl⟩; exact (hker v).mpr hv,
          fun hw ↦ ⟨(P.invariantSubmoduleMapEquiv R e p).symm w,
            (hker _).mp (by simpa using hw), by simp⟩⟩))
  have heqRange : (LinearMap.range (P.invariantToCycles R p)).map eKer.toLinearMap =
      LinearMap.range ((P.mapEquiv e).invariantToCycles R p) := by
    ext ⟨y, hy⟩
    simp only [Submodule.mem_map, LinearMap.mem_range]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨a, rfl⟩, heq⟩
      refine ⟨P.invariantSubmoduleMapEquiv R e (p + 1) a, Subtype.ext ?_⟩
      have heq' : (eKer (P.invariantToCycles R p a)).val = y := congrArg Subtype.val heq
      simpa [eKer, P.invariantBoundary_invariantSubmoduleMapEquiv R e p a] using heq'
    · rintro ⟨b, hb⟩
      let a := (P.invariantSubmoduleMapEquiv R e (p + 1)).symm b
      refine ⟨P.invariantToCycles R p a, ⟨a, rfl⟩, Subtype.ext ?_⟩
      have hba : P.invariantSubmoduleMapEquiv R e (p + 1) a = b :=
        (P.invariantSubmoduleMapEquiv R e (p + 1)).apply_symm_apply b
      have hb' : (P.mapEquiv e).invariantBoundary R p b = y := congrArg Subtype.val hb
      simpa [eKer, ← P.invariantBoundary_invariantSubmoduleMapEquiv R e p a, hba] using hb'
  exact (P.pathHomologyEquiv R p).trans <|
    (Submodule.Quotient.equiv _ _ eKer heqRange).trans ((P.mapEquiv e).pathHomologyEquiv R p).symm

/-- `pathHomologyMapEquiv` in degree `0` sends `[v]` to `[invariantSubmoduleMapEquiv v]`. -/
theorem pathHomologyMapEquiv_zero_symm_mk (P : PathComplex V) (R : Type u) [CommRing R]
    (e : V ≃ W) (v : P.invariantSubmodule R 0) :
    P.pathHomologyMapEquiv R e 0 ((P.pathHomologyZeroEquiv R).symm (Submodule.Quotient.mk v)) =
      ((P.mapEquiv e).pathHomologyZeroEquiv R).symm
        (Submodule.Quotient.mk (P.invariantSubmoduleMapEquiv R e 0 v)) := by
  rw [P.pathHomologyZeroEquiv_symm_mk, (P.mapEquiv e).pathHomologyZeroEquiv_symm_mk]
  dsimp only [pathHomologyMapEquiv]
  rw [LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply, LinearEquiv.trans_apply]
  rfl

/-- Over a Noetherian commutative ring and finite vertex type `V`, `P.invariantSubmodule R p` is
finitely generated. -/
instance instModuleFiniteInvariantSubmodule {R : Type*} [CommRing R] [IsNoetherianRing R]
    [Finite V] (P : PathComplex V) (p : ℕ) : Module.Finite R (P.invariantSubmodule R p) := by
  have : Finite (RegularPath V p) := Subtype.finite
  have : IsNoetherian R (RegularPathSpace R V p) :=
    isNoetherian_of_isNoetherianRing_of_finite R (RegularPathSpace R V p)
  exact inferInstance

/-- Over a Noetherian commutative ring and finite vertex type `V`, `(P.chainComplex R).X i` is
finitely generated. -/
instance instModuleFiniteChainComplexX {R : Type u} [CommRing R] [IsNoetherianRing R] [Finite V]
    (P : PathComplex V) (i : ℤ) : Module.Finite R ((P.chainComplex R).X i) := by
  cases i with
  | ofNat p => exact P.instModuleFiniteInvariantSubmodule p
  | negSucc _ =>
    change Module.Finite R (⊥ : Submodule R (RegularPathSpace R V 0)); infer_instance

/-- Over a Noetherian commutative ring and finite vertex type `V`, `P.pathHomology R p` is
finitely generated. -/
instance instModuleFinitePathHomology {R : Type u} [CommRing R] [IsNoetherianRing R] [Finite V]
    (P : PathComplex V) (p : ℕ) : Module.Finite R (P.pathHomology R p) := by
  have : IsNoetherian R (P.invariantSubmodule R p) :=
    isNoetherian_of_isNoetherianRing_of_finite R (P.invariantSubmodule R p)
  exact Module.Finite.equiv (P.pathHomologyEquiv R p).symm

/-- `P` has bounded $\partial$-invariant chains over `R` if $\Omega_p(P; R)$ is trivial above some
degree `N`. -/
def HasBoundedInvariant (P : PathComplex V) (R : Type*) [CommRing R] : Prop :=
  ∃ N : ℕ, ∀ p > N, Subsingleton (P.invariantSubmodule R p)

theorem hasBoundedInvariant_def (P : PathComplex V) (R : Type*) [CommRing R] :
    P.HasBoundedInvariant R =
      ∃ N : ℕ, ∀ p > N, Subsingleton (P.invariantSubmodule R p) := by rfl

@[grind =] theorem hasBoundedInvariant_iff (P : PathComplex V) (R : Type*) [CommRing R] :
    P.HasBoundedInvariant R ↔
      ∃ N : ℕ, ∀ p > N, Subsingleton (P.invariantSubmodule R p) := by rfl

/-- If `P.allowed p` is empty above `N`, then `P` has bounded $\partial$-invariant chains. -/
theorem hasBoundedInvariant_of_allowed_empty_above {P : PathComplex V} (R : Type*) [CommRing R]
    (N : ℕ) (hN : ∀ p > N, P.allowed p = ∅) : P.HasBoundedInvariant R := by
  rw [hasBoundedInvariant_iff]
  refine ⟨N, fun p hp ↦ ?_⟩
  have hbot : P.invariantSubmodule R p = ⊥ := by
    refine le_bot_iff.mp (le_trans (P.invariantSubmodule_le_allowedSubmodule R p) ?_)
    intro v hv; rw [mem_allowedSubmodule_iff, hN p hp] at hv
    ext γ; exact hv γ (Set.notMem_empty γ)
  rw [hbot]; infer_instance

/-- Every degree-truncated path complex `P.truncate N` has bounded $\partial$-invariant chains. -/
theorem hasBoundedInvariant_truncate (P : PathComplex V) (R : Type*) [CommRing R] (N : ℕ) :
    (P.truncate N).HasBoundedInvariant R :=
  hasBoundedInvariant_of_allowed_empty_above R N fun _ hp ↦ truncate_allowed_of_gt P hp

/-- Under `P.HasBoundedInvariant R` over a nontrivial commutative ring `R`, only finitely many
degrees `i : ℤ` have nonzero `Module.finrank R ((P.chainComplex R).X i)`. -/
theorem finite_finrank_chainComplex_X_ne_zero {R : Type u} [CommRing R] [Nontrivial R]
    {P : PathComplex V} (hP : P.HasBoundedInvariant R) :
    {i : ℤ | Module.finrank R ((P.chainComplex R).X i) ≠ 0}.Finite := by
  obtain ⟨N, hN⟩ := (P.hasBoundedInvariant_iff R).mp hP
  have : StrongRankCondition R := commRing_strongRankCondition R
  refine ((Set.finite_le_nat N).image Int.ofNat).subset fun i hi ↦ ?_
  rw [Set.mem_ofPred_eq] at hi
  cases i with
  | negSucc k =>
    have : Subsingleton ((P.chainComplex R).X (Int.negSucc k)) :=
      P.subsingleton_chainComplex_X_of_lt_zero R (Int.negSucc_lt_zero k)
    exact absurd Module.finrank_zero_of_subsingleton hi
  | ofNat p =>
    refine ⟨p, ?_, rfl⟩
    by_contra hgt
    have : Subsingleton ((P.chainComplex R).X (Int.ofNat p)) := hN p (Nat.lt_of_not_ge hgt)
    exact hi Module.finrank_zero_of_subsingleton

end Homology
end PathComplex
end PathHomology

namespace Digraph
section IsoHomology
variable {R : Type u} {V : Type v} {W : Type w}

private noncomputable def invariantSubmoduleCongr {P₁ P₂ : PathHomology.PathComplex W}
    (h : P₁ = P₂) (R : Type u) [CommRing R] (p : ℕ) :
    P₁.invariantSubmodule R p ≃ₗ[R] P₂.invariantSubmodule R p := by
  cases h; exact LinearEquiv.refl R _

private theorem invariantSubmoduleCongr_coe {P₁ P₂ : PathHomology.PathComplex W}
    (h : P₁ = P₂) (R : Type u) [CommRing R] (p : ℕ) (v : P₁.invariantSubmodule R p) :
    (invariantSubmoduleCongr h R p v : PathHomology.RegularPathSpace R W p) = v.val := by
  subst h; rfl

private theorem eqToIso_chainComplex_hom_f {P₁ P₂ : PathHomology.PathComplex W}
    (h : P₁ = P₂) (R : Type u) [CommRing R] (p : ℕ) (w : (P₁.chainComplex R).X (p : ℤ)) :
    (P₂.chainComplexXEquiv R p
        ((eqToIso (congrArg (fun P : PathHomology.PathComplex W ↦ P.chainComplex R)
            h)).hom.f (p : ℤ) w) : PathHomology.RegularPathSpace R W p) =
      (P₁.chainComplexXEquiv R p w : PathHomology.RegularPathSpace R W p) := by
  subst h; rfl

private noncomputable def pathHomologyCongr {P₁ P₂ : PathHomology.PathComplex W}
    (h : P₁ = P₂) (R : Type u) [CommRing R] (p : ℕ) :
    (P₁.pathHomology R p) ≃ₗ[R] (P₂.pathHomology R p) := by
  cases h; exact LinearEquiv.refl R _

private theorem pathHomologyCongr_zero_symm_mk {P₁ P₂ : PathHomology.PathComplex W}
    (h : P₁ = P₂) (R : Type u) [CommRing R] (v : P₁.invariantSubmodule R 0) :
    pathHomologyCongr h R 0 ((P₁.pathHomologyZeroEquiv R).symm (Submodule.Quotient.mk v)) =
      (P₂.pathHomologyZeroEquiv R).symm
        (Submodule.Quotient.mk (invariantSubmoduleCongr h R 0 v)) := by
  subst h; rfl

/-- A digraph isomorphism `φ : G₁.Iso G₂` induces an `R`-linear isomorphism on
$\partial$-invariant chain spaces $\Omega_p$ in every degree `p : ℕ`. -/
noncomputable def Iso.invariantSubmoduleEquiv [CommRing R] [Nonempty V] [Nonempty W]
    {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) (p : ℕ) :
    (G₁.pathComplex hG₁).invariantSubmodule R p ≃ₗ[R]
      (G₂.pathComplex (φ.isLoopless_iff.mp hG₁)).invariantSubmodule R p :=
  ((G₁.pathComplex hG₁).invariantSubmoduleMapEquiv R φ.toEquiv p).trans
    (invariantSubmoduleCongr (φ.mapEquiv_pathComplex hG₁) R p)

/-- Underlying regular-path action of `Iso.invariantSubmoduleEquiv`. -/
@[simp] theorem Iso.invariantSubmoduleEquiv_apply_coe [CommRing R] [Nonempty V] [Nonempty W]
    {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) (p : ℕ)
    (v : (G₁.pathComplex hG₁).invariantSubmodule R p) :
    (φ.invariantSubmoduleEquiv hG₁ p v : PathHomology.RegularPathSpace R W p) =
      PathHomology.RegularPathSpace.mapEquiv R φ.toEquiv p v.val := by
  dsimp only [Iso.invariantSubmoduleEquiv, LinearEquiv.trans_apply]
  rw [invariantSubmoduleCongr_coe, PathHomology.PathComplex.invariantSubmoduleMapEquiv_coe]

/-- A digraph isomorphism `φ : G₁.Iso G₂` between loopless digraphs in the same vertex universe
induces an isomorphism of GLMY chain complexes. -/
noncomputable def Iso.chainComplexIso {V' : Type v} [CommRing R] [Nonempty V] [Nonempty V']
    {G₁ : Digraph V} {G₂ : Digraph V'} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) :
    (G₁.pathComplex hG₁).chainComplex R ≅
      (G₂.pathComplex (φ.isLoopless_iff.mp hG₁)).chainComplex R :=
  ((G₁.pathComplex hG₁).chainComplexMapIso R φ.toEquiv) ≪≫
    eqToIso (congrArg (fun P : PathHomology.PathComplex V' ↦ P.chainComplex R)
      (φ.mapEquiv_pathComplex hG₁))

/-- On non-negative degree `p`, `Iso.chainComplexIso` acts via `RegularPathSpace.mapEquiv`. -/
theorem Iso.chainComplexIso_hom_f_ofNat {V' : Type v} [CommRing R] [Nonempty V] [Nonempty V']
    {G₁ : Digraph V} {G₂ : Digraph V'} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) (p : ℕ)
    (v : (G₁.pathComplex hG₁).invariantSubmodule R p) :
    ((G₂.pathComplex (φ.isLoopless_iff.mp hG₁)).chainComplexXEquiv R p
        (((φ.chainComplexIso hG₁).hom.f (p : ℤ))
          ((G₁.pathComplex hG₁).chainComplexXEquiv R p |>.symm v)) :
      PathHomology.RegularPathSpace R V' p) =
      PathHomology.RegularPathSpace.mapEquiv R φ.toEquiv p v.val := by
  dsimp only [Iso.chainComplexIso, Iso.trans_hom, HomologicalComplex.comp_f,
    ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply]
  rw [eqToIso_chainComplex_hom_f (φ.mapEquiv_pathComplex hG₁)]
  erw [PathHomology.PathComplex.chainComplexMapIso_hom_f_ofNat]
  exact PathHomology.PathComplex.invariantSubmoduleMapEquiv_coe _ R φ.toEquiv v

/-- A digraph isomorphism `φ : G₁.Iso G₂` induces an `R`-linear isomorphism on GLMY path
homology in every degree `p : ℕ`. -/
noncomputable def Iso.pathHomologyEquiv [CommRing R] [Nonempty V] [Nonempty W]
    {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless) (p : ℕ) :
    ((G₁.pathComplex hG₁).pathHomology R p) ≃ₗ[R]
      ((G₂.pathComplex (φ.isLoopless_iff.mp hG₁)).pathHomology R p) :=
  ((G₁.pathComplex hG₁).pathHomologyMapEquiv R φ.toEquiv p).trans
    (pathHomologyCongr (φ.mapEquiv_pathComplex hG₁) R p)

/-- In degree `0`, `Iso.pathHomologyEquiv` sends `[v]` to `[φ.invariantSubmoduleEquiv hG₁ 0 v]`.
-/
theorem Iso.pathHomologyEquiv_zero_symm_mk [CommRing R] [Nonempty V] [Nonempty W]
    {G₁ : Digraph V} {G₂ : Digraph W} (φ : G₁.Iso G₂) (hG₁ : G₁.IsLoopless)
    (v : (G₁.pathComplex hG₁).invariantSubmodule R 0) :
    φ.pathHomologyEquiv hG₁ 0
        (((G₁.pathComplex hG₁).pathHomologyZeroEquiv R).symm (Submodule.Quotient.mk v)) =
      ((G₂.pathComplex (φ.isLoopless_iff.mp hG₁)).pathHomologyZeroEquiv R).symm
        (Submodule.Quotient.mk (φ.invariantSubmoduleEquiv hG₁ 0 v)) := by
  dsimp only [Iso.pathHomologyEquiv, LinearEquiv.trans_apply]
  rw [PathHomology.PathComplex.pathHomologyMapEquiv_zero_symm_mk,
    pathHomologyCongr_zero_symm_mk]
  rfl

end IsoHomology
end Digraph

namespace PathHomology

section InnerProduct
variable {R : Type u} {V : Type v}

/-- Bilinear standard pairing on `PathSpace R V p` over any commutative ring `R`, defined by
$\langle u, v \rangle = \sum_{\gamma} u(\gamma) v(\gamma)$. -/
noncomputable def pathStdPairing (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    PathSpace R V p →ₗ[R] PathSpace R V p →ₗ[R] R where
  toFun u :=
    { toFun := fun v ↦ u.sum fun γ c ↦ c * v γ
      map_add' := fun v₁ v₂ ↦ by simp_rw [add_apply, mul_add]; exact Finsupp.sum_add
      map_smul' := fun r v ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, Finsupp.sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ ↦ by ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    change (u₁ + u₂).sum (fun γ c ↦ c * v γ) =
      u₁.sum (fun γ c ↦ c * v γ) + u₂.sum (fun γ c ↦ c * v γ)
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul (v _))
      (fun _ c₁ c₂ ↦ add_mul c₁ c₂ (v _))
  map_smul' r u := LinearMap.ext fun v ↦ by
    change (r • u).sum (fun γ c ↦ c * v γ) = r * u.sum (fun γ c ↦ c * v γ)
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul (v _)), Finsupp.mul_sum]
    exact Finsupp.sum_congr fun _ _ ↦ by rw [smul_eq_mul, mul_assoc]

theorem pathStdPairing_apply [CommRing R] {p : ℕ} (u v : PathSpace R V p) :
    pathStdPairing R V p u v = u.sum fun γ c ↦ c * v γ := by simp [pathStdPairing]

@[simp, grind =] theorem pathStdPairing_pathBasisElem [CommRing R] {p : ℕ}
    (γ δ : ElementaryPath V p) [Decidable (γ = δ)] :
    pathStdPairing R V p (pathBasisElem R γ) (pathBasisElem R δ) = if γ = δ then 1 else 0 := by
  rw [pathStdPairing_apply, pathBasisElem_def, Finsupp.sum_single_index (zero_mul _), one_mul]
  by_cases h : γ = δ
  · subst h; rw [pathBasisElem_self, ite_eq_left rfl]
  · rw [pathBasisElem_of_ne (Ne.symm h), ite_eq_right h]

/-- Symmetry of the standard bilinear pairing on `PathSpace R V p`. -/
theorem pathStdPairing_comm [CommRing R] {p : ℕ} (u v : PathSpace R V p) :
    pathStdPairing R V p u v = pathStdPairing R V p v u := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
  | single γ c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v₁ v₂ h₁ h₂ => simp [map_add, h₁, h₂]
    | single δ d =>
      rw [pathStdPairing_apply, pathStdPairing_apply, Finsupp.sum_single_index (zero_mul _),
        Finsupp.sum_single_index (zero_mul _)]
      by_cases h : γ = δ <;> simp [h, mul_comm]

/-- Vertex-wise product formula for `pathStdPairing` on elementary basis paths. -/
theorem pathStdPairing_pathBasisElem_prod [CommRing R] {p : ℕ}
    (γ δ : ElementaryPath V p) [DecidableEq V] :
    pathStdPairing R V p (pathBasisElem R γ) (pathBasisElem R δ) =
      ∏ i : Fin (p + 1), if γ i = δ i then (1 : R) else 0 := by
  rw [pathStdPairing_pathBasisElem]
  split_ifs with h
  · subst h; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

/-- Multiplicativity of `pathStdPairing` with respect to `pathJoin`. -/
theorem pathStdPairing_pathJoin [CommRing R] {n m : ℕ}
    (ξ₁ ξ₂ : PathSpace R V n) (η₁ η₂ : PathSpace R V m) :
    pathStdPairing R V (n + m + 1) (pathJoin R ξ₁ η₁) (pathJoin R ξ₂ η₂) =
      pathStdPairing R V n ξ₁ ξ₂ * pathStdPairing R V m η₁ η₂ := by
  classical
  induction ξ₁ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, add_mul]
  | single p₁ c₁ =>
    induction ξ₂ using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, add_mul]
    | single p₂ c₂ =>
      induction η₁ using Finsupp.induction_linear with
      | zero => simp
      | add _ _ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂, mul_add]
      | single q₁ e₁ =>
        induction η₂ using Finsupp.induction_linear with
        | zero => simp
        | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂, mul_add]
        | single q₂ e₂ =>
          have hs {k} (p : ElementaryPath V k) (c : R) :
              Finsupp.single p c = c • pathBasisElem R p := by ext; simp [pathBasisElem_def]
          rw [hs, hs, hs, hs]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, pathJoin_pathBasisElem,
            pathStdPairing_pathBasisElem]
          have hiff : p₁.append q₁ = p₂.append q₂ ↔ p₁ = p₂ ∧ q₁ = q₂ :=
            ⟨fun h ↦ Prod.ext_iff.mp
                (@ElementaryPath.append_injective V n m (p₁, q₁) (p₂, q₂) h),
              fun ⟨hp, hq⟩ ↦ hp ▸ hq ▸ rfl⟩
          rw [ite_congr (propext hiff) (fun _ ↦ rfl) (fun _ ↦ rfl)]
          by_cases hp : p₁ = p₂ <;> by_cases hq : q₁ = q₂ <;> simp [hp, hq]; ring

/-- Orthogonality $I_p(V; R) \perp R_p(V; R)$ under `pathStdPairing`. -/
theorem pathStdPairing_eq_zero_of_mem_irregular_of_mem_regular [CommRing R] {p : ℕ}
    {ξ η : PathSpace R V p}
    (hξ : ξ ∈ irregularSubmodule R V p) (hη : η ∈ regularSubmodule R V p) :
    pathStdPairing R V p ξ η = 0 := by
  rw [pathStdPairing_apply, Finsupp.sum]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  by_cases hγ : γ.IsRegular
  · rw [mem_irregularSubmodule_iff.mp hξ γ hγ, zero_mul]
  · rw [mem_regularSubmodule_iff.mp hη γ hγ, mul_zero]

/-- Exact orthogonal-complement characterization $R_p(V; R) = I_p(V; R)^\perp$. -/
theorem mem_regularSubmodule_iff_forall_pathStdPairing_irregular [CommRing R] {p : ℕ}
    (η : PathSpace R V p) :
    η ∈ regularSubmodule R V p ↔
      ∀ ξ ∈ irregularSubmodule R V p, pathStdPairing R V p ξ η = 0 := by
  refine ⟨fun hη ξ hξ ↦ pathStdPairing_eq_zero_of_mem_irregular_of_mem_regular hξ hη,
    fun h ↦ mem_regularSubmodule_iff.mpr fun γ hγ ↦ ?_⟩
  have heval := h (pathBasisElem R γ) (pathBasisElem_mem_irregularSubmodule_of_not_isRegular hγ)
  rwa [pathStdPairing_apply, pathBasisElem_def, Finsupp.sum_single_index (zero_mul (η γ)),
    one_mul] at heval

/-- Exact orthogonal-complement characterization $I_p(V; R) = R_p(V; R)^\perp$. -/
theorem mem_irregularSubmodule_iff_forall_pathStdPairing_regular [CommRing R] {p : ℕ}
    (ξ : PathSpace R V p) :
    ξ ∈ irregularSubmodule R V p ↔
      ∀ η ∈ regularSubmodule R V p, pathStdPairing R V p ξ η = 0 := by
  refine ⟨fun hξ η hη ↦ pathStdPairing_eq_zero_of_mem_irregular_of_mem_regular hξ hη,
    fun h ↦ mem_irregularSubmodule_iff.mpr fun γ hγ ↦ ?_⟩
  have heval := h (pathBasisElem R γ) (pathBasisElem_mem_regularSubmodule_of hγ)
  rwa [pathStdPairing_comm, pathStdPairing_apply, pathBasisElem_def,
    Finsupp.sum_single_index (zero_mul (ξ γ)), one_mul] at heval

/-- Canonical Euclidean inner product on $\Lambda_p(V; \mathbb{R})$ making elementary `p`-paths
orthonormal. -/
@[expose] noncomputable def pathInner (V : Type*) (p : ℕ) :
    PathSpace ℝ V p →ₗ[ℝ] PathSpace ℝ V p →ₗ[ℝ] ℝ :=
  pathStdPairing ℝ V p

theorem pathInner_apply (V : Type*) (p : ℕ) (ξ η : PathSpace ℝ V p) :
    pathInner V p ξ η = ξ.sum fun γ a ↦ a * η γ := pathStdPairing_apply ξ η

@[simp, grind =] theorem pathInner_pathBasisElem {p : ℕ} (γ δ : ElementaryPath V p)
    [Decidable (γ = δ)] :
    pathInner V p (pathBasisElem ℝ γ) (pathBasisElem ℝ δ) = if γ = δ then 1 else 0 :=
  pathStdPairing_pathBasisElem γ δ

/-- Symmetry of `PathHomology.pathInner`. -/
theorem pathInner_symm {p : ℕ} (ξ η : PathSpace ℝ V p) :
    pathInner V p ξ η = pathInner V p η ξ :=
  pathStdPairing_comm ξ η

/-- Nonnegativity `0 ≤ pathInner V p ξ ξ` on $\Lambda_p(V; \mathbb{R})$. -/
theorem pathInner_self_nonneg {p : ℕ} (ξ : PathSpace ℝ V p) : 0 ≤ pathInner V p ξ ξ := by
  rw [pathInner_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun γ _ ↦ mul_self_nonneg (ξ γ)

/-- Positive definiteness `pathInner V p ξ ξ = 0 ↔ ξ = 0` on $\Lambda_p(V; \mathbb{R})$. -/
theorem pathInner_self_eq_zero_iff {p : ℕ} (ξ : PathSpace ℝ V p) :
    pathInner V p ξ ξ = 0 ↔ ξ = 0 := by
  rw [pathInner_apply, Finsupp.sum,
    Finset.sum_eq_zero_iff_of_nonneg fun γ _ ↦ mul_self_nonneg (ξ γ)]
  refine ⟨fun h ↦ Finsupp.ext fun γ ↦ ?_, fun h ↦ by simp [h]⟩
  by_cases hγ : γ ∈ ξ.support
  · exact mul_self_eq_zero.mp (h γ hγ)
  · exact Finsupp.notMem_support_iff.mp hγ

/-- Vertex-wise product formula for `pathInner` on elementary basis paths. -/
theorem pathInner_pathBasisElem_prod {p : ℕ} (γ δ : ElementaryPath V p) [DecidableEq V] :
    pathInner V p (pathBasisElem ℝ γ) (pathBasisElem ℝ δ) =
      ∏ i : Fin (p + 1), if γ i = δ i then (1 : ℝ) else 0 :=
  pathStdPairing_pathBasisElem_prod γ δ

/-- Multiplicativity of `pathInner` with respect to `pathJoin`. -/
theorem pathInner_pathJoin {n m : ℕ}
    (ξ₁ ξ₂ : PathSpace ℝ V n) (η₁ η₂ : PathSpace ℝ V m) :
    pathInner V (n + m + 1) (pathJoin ℝ ξ₁ η₁) (pathJoin ℝ ξ₂ η₂) =
      pathInner V n ξ₁ ξ₂ * pathInner V m η₁ η₂ :=
  pathStdPairing_pathJoin ξ₁ ξ₂ η₁ η₂

/-- Canonical Euclidean inner product on $\mathcal{R}_p(V; \mathbb{R})$ transferred from
$\Lambda_p(V; \mathbb{R})$ via `ofRegularPathSpace`. -/
@[expose] noncomputable def regPathInner (V : Type*) (p : ℕ) :
    RegularPathSpace ℝ V p →ₗ[ℝ] RegularPathSpace ℝ V p →ₗ[ℝ] ℝ :=
  LinearMap.compl₁₂ (pathInner V p) (ofRegularPathSpace ℝ V p) (ofRegularPathSpace ℝ V p)

theorem regPathInner_def (V : Type*) (p : ℕ) (x y : RegularPathSpace ℝ V p) :
    regPathInner V p x y = pathInner V p (ofRegularPathSpace ℝ V p x)
      (ofRegularPathSpace ℝ V p y) := rfl

@[simp, grind =] theorem regPathInner_regBasisElem {p : ℕ} (γ δ : RegularPath V p)
    [Decidable (γ = δ)] :
    regPathInner V p (regBasisElem ℝ γ) (regBasisElem ℝ δ) = if γ = δ then 1 else 0 := by
  rw [regPathInner_def, ofRegularPathSpace_regBasisElem, ofRegularPathSpace_regBasisElem]
  classical
  rw [pathInner_pathBasisElem]
  simp [Subtype.ext_iff]

/-- Symmetry of `regPathInner` on $\mathcal{R}_p(V; \mathbb{R})$. -/
theorem regPathInner_symm {p : ℕ} (x y : RegularPathSpace ℝ V p) :
    regPathInner V p x y = regPathInner V p y x :=
  pathInner_symm _ _

/-- Nonnegativity of `regPathInner` on $\mathcal{R}_p(V; \mathbb{R})$. -/
theorem regPathInner_self_nonneg {p : ℕ} (x : RegularPathSpace ℝ V p) :
    0 ≤ regPathInner V p x x :=
  pathInner_self_nonneg _

/-- Positive definiteness of `regPathInner` on $\mathcal{R}_p(V; \mathbb{R})$. -/
theorem regPathInner_self_eq_zero_iff {p : ℕ} (x : RegularPathSpace ℝ V p) :
    regPathInner V p x x = 0 ↔ x = 0 := by
  rw [regPathInner_def, pathInner_self_eq_zero_iff]
  exact ⟨fun h ↦ ofRegularPathSpace_injective ℝ V p (h.trans (map_zero _).symm),
    fun h ↦ by simp [h]⟩

end InnerProduct

section RegularDimension

private def regularPathZeroEquiv (V : Type*) : RegularPath V 0 ≃ V where
  toFun γ := γ.val 0
  invFun v := RegularPath.singleton v
  left_inv γ := (RegularPath.eq_singleton γ).symm
  right_inv _ := by simp

private def regularPathSuccEquiv (V : Type*) (n : ℕ) :
    RegularPath V (n + 1) ≃ Σ γ : RegularPath V n, {v : V // v ≠ γ.val (Fin.last n)} where
  toFun γ :=
    ⟨γ.dropLast, ⟨γ.val (Fin.last (n + 1)), by
      have hn := ElementaryPath.isRegular_iff.mp γ.property (Fin.last n)
      rw [Fin.succ_last] at hn
      rw [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply]
      exact hn.symm⟩⟩
  invFun q :=
    ⟨Fin.snoc q.1.val q.2.val, ElementaryPath.isRegular_iff.mpr fun i ↦ Fin.lastCases
      (by rw [Fin.succ_last, Fin.snoc_castSucc, Fin.snoc_last]; exact q.2.property.symm)
      (fun j ↦ by
        have hsucc : (j.castSucc).succ = (j.succ).castSucc := Fin.ext rfl
        rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact ElementaryPath.isRegular_iff.mp q.1.property j) i⟩
  left_inv γ := by ext i; exact Fin.lastCases (by simp) (fun _ ↦ by simp) i
  right_inv q := by rcases q with ⟨⟨_, _⟩, ⟨_, _⟩⟩; ext <;> simp

/-- Exact cardinality of regular `p`-paths on a finite vertex set `V`. -/
theorem card_regularPath (V : Type*) [Fintype V] [DecidableEq V] (p : ℕ) :
    Fintype.card (RegularPath V p) = Fintype.card V * (Fintype.card V - 1) ^ p := by
  induction p with
  | zero => rw [Fintype.card_congr (regularPathZeroEquiv V), pow_zero, mul_one]
  | succ p ih =>
    rw [Fintype.card_congr (regularPathSuccEquiv V p), Fintype.card_sigma]
    have hcard : ∀ γ : RegularPath V p,
        Fintype.card {v : V // v ≠ γ.val (Fin.last p)} = Fintype.card V - 1 := fun γ ↦ by
      have heq : {v : V // v = γ.val (Fin.last p)} ≃ Unit :=
        ⟨fun _ ↦ (), fun _ ↦ ⟨γ.val (Fin.last p), rfl⟩,
          fun ⟨_, hv⟩ ↦ Subtype.ext hv.symm, fun _ ↦ rfl⟩
      rw [Fintype.card_subtype_compl, Fintype.card_congr heq, Fintype.card_punit]
    simp only [hcard, Finset.sum_const, Finset.card_univ, smul_eq_mul, ih, pow_succ, mul_assoc]

/-- Over a commutative ring satisfying `StrongRankCondition` and finite `V`, the `finrank` of
`RegularPathSpace R V p` equals `|V| * (|V| - 1)^p`. -/
theorem finrank_regularPathSpace (R : Type*) [CommRing R] [StrongRankCondition R]
    (V : Type*) [Fintype V] (p : ℕ) :
    Module.finrank R (RegularPathSpace R V p) = Fintype.card V * (Fintype.card V - 1) ^ p := by
  classical rw [Module.finrank_finsupp_self, card_regularPath]

end RegularDimension

section SimplicialOperators

/-- Positive-degree unsigned `i`-th simplicial face operator
$\delta_i \colon \Lambda_{m+1}(V; R) \to \Lambda_m(V; R)$ sending
$e_\gamma \mapsto e_{\delta_i\gamma}$. -/
@[expose] noncomputable def simplicialFaceSucc (R : Type*) [CommRing R] (V : Type*) (m : ℕ)
    (i : Fin (m + 2)) : PathSpace R V (m + 1) →ₗ[R] PathSpace R V m :=
  Finsupp.linearCombination R fun γ ↦ pathBasisElem R (γ.deleteAt i)

theorem simplicialFaceSucc_def (R : Type*) [CommRing R] (V : Type*) (m : ℕ) (i : Fin (m + 2)) :
    simplicialFaceSucc R V m i =
      Finsupp.linearCombination R fun γ ↦ pathBasisElem R (γ.deleteAt i) := rfl

@[simp, grind =] theorem simplicialFaceSucc_pathBasisElem (R : Type*) [CommRing R] {V : Type*}
    (m : ℕ) (i : Fin (m + 2)) (γ : ElementaryPath V (m + 1)) :
    simplicialFaceSucc R V m i (pathBasisElem R γ) = pathBasisElem R (γ.deleteAt i) := by
  simp [simplicialFaceSucc_def, pathBasisElem_def]

/-- The `j`-th simplicial degeneracy operator
$s_j \colon \Lambda_n(V; R) \to \Lambda_{n+1}(V; R)$ duplicating vertex `j`. -/
@[expose] noncomputable def simplicialDegeneracy (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) : PathSpace R V n →ₗ[R] PathSpace R V (n + 1) :=
  Finsupp.linearCombination R fun γ ↦ pathBasisElem R (γ.duplicateAt j)

theorem simplicialDegeneracy_def (R : Type*) [CommRing R] (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    simplicialDegeneracy R V n j =
      Finsupp.linearCombination R fun γ ↦ pathBasisElem R (γ.duplicateAt j) := rfl

@[simp, grind =] theorem simplicialDegeneracy_pathBasisElem (R : Type*) [CommRing R] {V : Type*}
    (n : ℕ) (j : Fin (n + 1)) (γ : ElementaryPath V n) :
    simplicialDegeneracy R V n j (pathBasisElem R γ) = pathBasisElem R (γ.duplicateAt j) := by
  simp [simplicialDegeneracy_def, pathBasisElem_def]

/-- The image of `simplicialDegeneracy R V n j` lies in `irregularSubmodule R V (n + 1)`. -/
theorem simplicialDegeneracy_mem_irregularSubmodule (R : Type*) [CommRing R] (V : Type*) (n : ℕ)
    (j : Fin (n + 1)) (ξ : PathSpace R V n) :
    simplicialDegeneracy R V n j ξ ∈ irregularSubmodule R V (n + 1) := by
  induction ξ using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ih₁ ih₂ => rw [map_add]; exact Submodule.add_mem _ ih₁ ih₂
  | single γ a =>
    have hs : Finsupp.single γ a = a • pathBasisElem R γ := by ext; simp [pathBasisElem_def]
    rw [hs, map_smul, simplicialDegeneracy_pathBasisElem]
    exact Submodule.smul_mem _ _
      (pathBasisElem_mem_irregularSubmodule_of_not_isRegular
        (ElementaryPath.not_isRegular_duplicateAt j γ))

/-- Degeneracies vanish under `toRegularPathSpace R V (n + 1)`. -/
@[simp, grind =] theorem toRegularPathSpace_comp_simplicialDegeneracy (R : Type*) [CommRing R]
    (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    (toRegularPathSpace R V (n + 1)).comp (simplicialDegeneracy R V n j) = 0 :=
  pathSpace_linearMap_ext fun γ ↦ by
    rw [LinearMap.comp_apply, LinearMap.zero_apply, ← LinearMap.mem_ker, ker_toRegularPathSpace]
    exact simplicialDegeneracy_mem_irregularSubmodule R V n j (pathBasisElem R γ)

private theorem succAbove_comp_succAbove_of_lt {m : ℕ} {i j : Fin (m + 2)} (hij : i < j) :
    j.succAbove ∘ (⟨i.val, by omega⟩ : Fin (m + 1)).succAbove =
      i.succAbove ∘ (⟨j.val - 1, by omega⟩ : Fin (m + 1)).succAbove := by
  ext k
  simp only [Function.comp_apply, Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- First simplicial identity $\delta_i \circ \delta_j = \delta_{j-1} \circ \delta_i$ in positive
target degrees (`simplicialFaceSucc`). -/
theorem simplicialFaceSucc_comp_simplicialFaceSucc (R : Type*) [CommRing R] (V : Type*) (m : ℕ)
    {i j : Fin (m + 3)} (hij : i < j) :
    (simplicialFaceSucc R V m ⟨i.val, by omega⟩).comp (simplicialFaceSucc R V (m + 1) j) =
      (simplicialFaceSucc R V m ⟨j.val - 1, by omega⟩).comp
        (simplicialFaceSucc R V (m + 1) i) :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, simplicialFaceSucc_pathBasisElem,
      ElementaryPath.deleteAt_def]
    congr 1
    rw [Function.comp_assoc, succAbove_comp_succAbove_of_lt hij, ← Function.comp_assoc]

private theorem insertNth_apply_succAbove_nondep {V : Type*} {n : ℕ}
    (i : Fin (n + 2)) (a : V) (p : Fin (n + 1) → V) (k : Fin (n + 1)) :
    Fin.insertNth (α := fun _ ↦ V) i a p (i.succAbove k) = p k :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ V) i a p k

private theorem insertNth_apply_same_nondep {V : Type*} {n : ℕ}
    (i : Fin (n + 2)) (a : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i a p i = a :=
  Fin.insertNth_apply_same (α := fun _ ↦ V) i a p

private theorem insertNth_comp_succAbove_succ {V : Type*} {n : ℕ}
    (j : Fin (n + 1)) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc (p j) p ∘ j.succ.succAbove = p := by
  ext t
  simp only [Function.comp_apply]
  rcases lt_trichotomy t j with hlt | rfl | hgt
  · have hsucc : j.succ.succAbove t = j.castSucc.succAbove t := by
      rw [Fin.succAbove_succ_of_le _ _ hlt.le, Fin.succAbove_castSucc_of_lt _ _ hlt]
    rw [hsucc, insertNth_apply_succAbove_nondep]
  · rw [Fin.succAbove_succ_self, insertNth_apply_same_nondep]
  · have hsucc : j.succ.succAbove t = j.castSucc.succAbove t := by
      rw [Fin.succAbove_succ_of_lt _ _ hgt, Fin.succAbove_castSucc_of_le _ _ hgt.le]
    rw [hsucc, insertNth_apply_succAbove_nondep]

private theorem insertNth_comp_succAbove_gen {V : Type*} {m : ℕ}
    {j : Fin (m + 2)} {j' : Fin (m + 1)} {i : Fin (m + 3)} {i' : Fin (m + 2)}
    (hp : i'.succAbove j' = j)
    (hi : i.succAbove j'.castSucc = j.castSucc)
    (hcomm : ∀ s : Fin (m + 1), i.succAbove (j'.castSucc.succAbove s) =
      j.castSucc.succAbove (i'.succAbove s))
    (p : Fin (m + 2) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc (p j) p ∘ i.succAbove =
      Fin.insertNth (α := fun _ ↦ V) j'.castSucc ((p ∘ i'.succAbove) j')
        (p ∘ i'.succAbove) := by
  have hpj : (p ∘ i'.succAbove) j' = p j := by rw [Function.comp_apply, hp]
  rw [hpj]
  ext t
  simp only [Function.comp_apply]
  rcases eq_or_ne t j'.castSucc with rfl | hne
  · rw [insertNth_apply_same_nondep, hi, insertNth_apply_same_nondep]
  · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [insertNth_apply_succAbove_nondep, hcomm s, insertNth_apply_succAbove_nondep,
      Function.comp_apply]

private theorem insertNth_comp_succAbove_of_lt {V : Type*} {m : ℕ}
    {j : Fin (m + 2)} {i : Fin (m + 3)} {j' : Fin (m + 1)} {i' : Fin (m + 2)}
    (hj' : j'.val = j.val - 1) (hi' : i'.val = i.val) (hij : i.val < j.val)
    (p : Fin (m + 2) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc (p j) p ∘ i.succAbove =
      Fin.insertNth (α := fun _ ↦ V) j'.castSucc ((p ∘ i'.succAbove) j')
        (p ∘ i'.succAbove) := by
  refine insertNth_comp_succAbove_gen (j' := j') (i' := i') ?_ ?_ (fun s ↦ ?_) p
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with hlt <;> simp only [Fin.ext_iff, Fin.val_succ, hj', hi'] at * <;> omega
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with hlt <;> simp only [Fin.ext_iff, Fin.val_succ, Fin.val_castSucc, hj'] at * <;>
      omega
  · simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, hj', hi'] at * <;> omega

private theorem insertNth_comp_succAbove_of_gt {V : Type*} {m : ℕ}
    {j : Fin (m + 2)} {i : Fin (m + 3)} {j' : Fin (m + 1)} {i' : Fin (m + 2)}
    (hj' : j'.val = j.val) (hi' : i'.val = i.val - 1) (hij : j.val + 1 < i.val)
    (p : Fin (m + 2) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc (p j) p ∘ i.succAbove =
      Fin.insertNth (α := fun _ ↦ V) j'.castSucc ((p ∘ i'.succAbove) j')
        (p ∘ i'.succAbove) := by
  refine insertNth_comp_succAbove_gen (j' := j') (i' := i') ?_ ?_ (fun s ↦ ?_) p
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with hlt <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, hj', hi'] at *; omega
  · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    split_ifs with hlt <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, hj'] at *; omega
  · simp only [Fin.succAbove, Fin.lt_def]
    split_ifs <;>
      simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, hj', hi'] at * <;> omega

/-- Second simplicial identity (`i < j` branch, `simplicialFaceSucc`):
$\delta_i \circ s_j = s_{j-1} \circ \delta_i$. -/
theorem simplicialFaceSucc_comp_simplicialDegeneracy_of_lt (R : Type*) [CommRing R] (V : Type*)
    (m : ℕ) {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : i < j.castSucc) :
    (simplicialFaceSucc R V (m + 1) i).comp (simplicialDegeneracy R V (m + 1) j) =
      (simplicialDegeneracy R V m
          ⟨j.val - 1, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩).comp
        (simplicialFaceSucc R V m
          ⟨i.val, by
            have := j.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_castSucc] at h; omega⟩) :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, simplicialDegeneracy_pathBasisElem,
      simplicialFaceSucc_pathBasisElem, ElementaryPath.deleteAt_def,
      ElementaryPath.duplicateAt_def, ElementaryPath.insertAt_def]
    have hlt : i.val < j.val := by have h := Fin.lt_def.mp hij; rwa [Fin.val_castSucc] at h
    exact congrArg (pathBasisElem R) (insertNth_comp_succAbove_of_lt rfl rfl hlt p)

/-- Second simplicial identity (`i = j` branch, `simplicialFaceSucc`):
$\delta_j \circ s_j = \mathrm{id}$. -/
@[simp, grind =] theorem simplicialFaceSucc_comp_simplicialDegeneracy_castSucc (R : Type*)
    [CommRing R] (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    (simplicialFaceSucc R V n j.castSucc).comp (simplicialDegeneracy R V n j) = LinearMap.id :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
      simplicialDegeneracy_pathBasisElem, simplicialFaceSucc_pathBasisElem,
      ElementaryPath.deleteAt_def, ElementaryPath.duplicateAt_def,
      ElementaryPath.insertAt_def, Fin.insertNth_comp_succAbove]

/-- Second simplicial identity (`i = j + 1` branch, `simplicialFaceSucc`):
$\delta_{j+1} \circ s_j = \mathrm{id}$. -/
@[simp, grind =] theorem simplicialFaceSucc_comp_simplicialDegeneracy_succ (R : Type*)
    [CommRing R] (V : Type*) (n : ℕ) (j : Fin (n + 1)) :
    (simplicialFaceSucc R V n j.succ).comp (simplicialDegeneracy R V n j) = LinearMap.id :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply,
      simplicialDegeneracy_pathBasisElem, simplicialFaceSucc_pathBasisElem,
      ElementaryPath.deleteAt_def, ElementaryPath.duplicateAt_def,
      ElementaryPath.insertAt_def, insertNth_comp_succAbove_succ]

/-- Second simplicial identity (`i > j + 1` branch, `simplicialFaceSucc`):
$\delta_i \circ s_j = s_j \circ \delta_{i-1}$. -/
theorem simplicialFaceSucc_comp_simplicialDegeneracy_of_gt (R : Type*) [CommRing R] (V : Type*)
    (m : ℕ) {j : Fin (m + 2)} {i : Fin (m + 3)} (hij : j.succ < i) :
    (simplicialFaceSucc R V (m + 1) i).comp (simplicialDegeneracy R V (m + 1) j) =
      (simplicialDegeneracy R V m
          ⟨j.val, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩).comp
        (simplicialFaceSucc R V m
          ⟨i.val - 1, by
            have := i.isLt; have h := Fin.lt_def.mp hij; rw [Fin.val_succ] at h; omega⟩) :=
  pathSpace_linearMap_ext fun p ↦ by
    simp only [LinearMap.coe_comp, Function.comp_apply, simplicialDegeneracy_pathBasisElem,
      simplicialFaceSucc_pathBasisElem, ElementaryPath.deleteAt_def,
      ElementaryPath.duplicateAt_def, ElementaryPath.insertAt_def]
    have hlt : j.val + 1 < i.val := by have h := Fin.lt_def.mp hij; rwa [Fin.val_succ] at h
    exact congrArg (pathBasisElem R) (insertNth_comp_succAbove_of_gt rfl rfl hlt p)

private theorem insertNth_apply_below_nondep {V : Type*} {n : ℕ}
    {i j : Fin (n + 1)} (h : i ≤ j) (a : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i.castSucc a p j.succ = p j := by
  rw [← Fin.succAbove_castSucc_of_le i j h, insertNth_apply_succAbove_nondep]

private theorem insertNth_apply_above_nondep {V : Type*} {n : ℕ}
    {i j : Fin (n + 1)} (h : i < j) (a : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) j.castSucc a p i.castSucc = p i := by
  rw [← Fin.succAbove_castSucc_of_lt j i h, insertNth_apply_succAbove_nondep]

private theorem succAbove_comm_of_le {n : ℕ} {i j : Fin (n + 1)} (hij : i ≤ j)
    (s : Fin (n + 1)) :
    j.succ.castSucc.succAbove (i.castSucc.succAbove s) =
      i.castSucc.castSucc.succAbove (j.castSucc.succAbove s) := by
  have : i.val ≤ j.val := hij
  simp only [Fin.succAbove, Fin.lt_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at * <;> omega

private theorem insertNth_castSucc_comm {V : Type*} {n : ℕ}
    {i j : Fin (n + 1)} (hij : i ≤ j) (a b : V) (p : Fin (n + 1) → V) :
    Fin.insertNth (α := fun _ ↦ V) i.castSucc.castSucc a
        (Fin.insertNth (α := fun _ ↦ V) j.castSucc b p) =
      Fin.insertNth (α := fun _ ↦ V) j.succ.castSucc b
        (Fin.insertNth (α := fun _ ↦ V) i.castSucc a p) := by
  ext x
  rcases eq_or_ne x i.castSucc.castSucc with rfl | hne
  · rw [insertNth_apply_same_nondep]
    have hsucc : j.succ.castSucc.succAbove i.castSucc = i.castSucc.castSucc :=
      Fin.succAbove_castSucc_of_lt j.succ i.castSucc (Fin.castSucc_lt_succ_iff.mpr hij)
    rw [← hsucc, insertNth_apply_succAbove_nondep, insertNth_apply_same_nondep]
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hne
    rw [insertNth_apply_succAbove_nondep]
    rcases lt_trichotomy k j.castSucc with hkj | rfl | hjk
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hkj.ne
      rw [insertNth_apply_succAbove_nondep, ← succAbove_comm_of_le hij s,
        insertNth_apply_succAbove_nondep, insertNth_apply_succAbove_nondep]
    · have hj_eq : i.castSucc.castSucc.succAbove j.castSucc = j.succ.castSucc := by
        rw [Fin.succAbove_castSucc_of_le _ _ (Fin.castSucc_le_castSucc_iff.mpr hij),
          Fin.castSucc_succ]
      rw [hj_eq, insertNth_apply_same_nondep, insertNth_apply_same_nondep]
    · obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq hjk.ne'
      rw [insertNth_apply_succAbove_nondep, ← succAbove_comm_of_le hij s,
        insertNth_apply_succAbove_nondep, insertNth_apply_succAbove_nondep]

/-- Third simplicial identity $s_i \circ s_j = s_{j+1} \circ s_i$ for $0 \le i \le j \le n$. -/
theorem simplicialDegeneracy_comp_simplicialDegeneracy (R : Type*) [CommRing R] (V : Type*)
    (n : ℕ) {i j : Fin (n + 1)} (hij : i ≤ j) :
    (simplicialDegeneracy R V (n + 1) i.castSucc).comp (simplicialDegeneracy R V n j) =
      (simplicialDegeneracy R V (n + 1) j.succ).comp (simplicialDegeneracy R V n i) := by
  refine pathSpace_linearMap_ext fun p ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, simplicialDegeneracy_pathBasisElem,
    ElementaryPath.duplicateAt_def, ElementaryPath.insertAt_def]
  congr 1
  rcases eq_or_lt_of_le hij with rfl | hij_lt
  · rw [insertNth_apply_same_nondep, Fin.castSucc_succ,
      insertNth_apply_below_nondep (le_refl i)]
    exact insertNth_castSucc_comm (le_refl i) (p i) (p i) p
  · rw [insertNth_apply_above_nondep hij_lt (p j) p,
      insertNth_apply_below_nondep hij (p i) p]
    exact insertNth_castSucc_comm hij (p i) (p j) p

end SimplicialOperators

section FinThreeWitnesses

/-- Directed `2`-path `0 → 1 → 2` on `Fin 3` without the shortcut arc `0 → 2`. -/
def directedTwoPathFin3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)

/-- Constructive decidability of adjacency in `directedTwoPathFin3`. -/
instance instDecidableRelDirectedTwoPathFin3Adj : DecidableRel directedTwoPathFin3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)))

/-- `directedTwoPathFin3` is loopless. -/
theorem isLoopless_directedTwoPathFin3 : directedTwoPathFin3.IsLoopless := by
  intro v hv; rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)

/-- Transitive triangle on `Fin 3` with arcs `0 → 1`, `1 → 2`, and `0 → 2`. -/
def transitiveTriangleFin3 : Digraph (Fin 3) where Adj u v := u < v

/-- Constructive decidability of adjacency in `transitiveTriangleFin3`. -/
instance instDecidableRelTransitiveTriangleFin3Adj : DecidableRel transitiveTriangleFin3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u < v))

/-- `transitiveTriangleFin3` is loopless. -/
theorem isLoopless_transitiveTriangleFin3 : transitiveTriangleFin3.IsLoopless :=
  fun _ hv ↦ lt_irrefl _ hv

private def path012Fin3 : RegularPath (Fin 3) 2 :=
  ⟨![0, 1, 2], ElementaryPath.isRegular_iff.mpr fun k ↦ by fin_cases k <;> decide⟩

private theorem eq_path012Fin3_of_mem_directedTwoPath {γ : RegularPath (Fin 3) 2}
    (hγ : γ ∈ (directedTwoPathFin3.pathComplex isLoopless_directedTwoPathFin3).allowed 2) :
    γ = path012Fin3 := by
  have h := Digraph.mem_pathComplex_allowed_iff.mp hγ
  have h0 : (γ.val 0 = 0 ∧ γ.val 1 = 1) ∨ (γ.val 0 = 1 ∧ γ.val 1 = 2) := h 0
  have h1 : (γ.val 1 = 0 ∧ γ.val 2 = 1) ∨ (γ.val 1 = 1 ∧ γ.val 2 = 2) := h 1
  apply RegularPath.ext; intro k
  fin_cases k <;>
    rcases h0 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases h1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ <;>
    simp_all [path012Fin3]

/-- On `directedTwoPathFin3`, `allowed 2` is nonempty while $\Omega_2 = \bot$, demonstrating
$\Omega_2(P) \subsetneq \mathcal{A}_2(P)$. -/
theorem invariantSubmodule_two_directedTwoPathFin3_lt :
    let P := directedTwoPathFin3.pathComplex isLoopless_directedTwoPathFin3
    (P.allowed 2).Nonempty ∧ P.invariantSubmodule ℝ 2 = ⊥ ∧
      P.invariantSubmodule ℝ 2 < P.allowedSubmodule ℝ 2 := by
  dsimp only
  let P := directedTwoPathFin3.pathComplex isLoopless_directedTwoPathFin3
  have hall : path012Fin3 ∈ P.allowed 2 := by
    rw [Digraph.mem_pathComplex_allowed_iff]; intro k; fin_cases k <;> decide
  have hbot : P.invariantSubmodule ℝ 2 = ⊥ := by
    rw [eq_bot_iff]; intro v hv
    have hv' := (P.mem_invariantSubmodule_succ (p := 1)).mp hv
    have hv_eq : v = v path012Fin3 • regBasisElem ℝ path012Fin3 := by
      ext γ; by_cases hγ : γ = path012Fin3
      · subst hγ; simp
      · have hnot : γ ∉ P.allowed 2 := fun hm ↦ hγ (eq_path012Fin3_of_mem_directedTwoPath hm)
        simp [hv'.1 γ hnot, regBasisElem_of_ne (Ne.symm hγ)]
    let e02 : RegularPath (Fin 3) 1 := RegularPath.pair (by decide : (0 : Fin 3) ≠ 2)
    have he02_not : e02 ∉ P.allowed 1 := by
      rw [Digraph.mem_pathComplex_allowed_iff]; intro h; have h0 := h 0
      simp [e02, directedTwoPathFin3] at h0
    have hbd0 := hv'.2 e02 he02_not
    rw [hv_eq, map_smul, regularBoundary_regBasisElem, Fin.sum_univ_three] at hbd0
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      smul_apply, add_apply, smul_eq_mul] at hbd0
    have hterm0 :
        (if h : (path012Fin3.val.deleteAt 0).IsRegular then
          (-1 : ℝ) ^ (0 : ℕ) • regBasisElem ℝ ⟨path012Fin3.val.deleteAt 0, h⟩
        else 0) e02 = 0 := by
      split_ifs with h0
      · rw [smul_apply, regBasisElem_of_ne]
        · simp
        · intro heq; have hval := congrArg (fun x : RegularPath (Fin 3) 1 ↦ x.val 0) heq
          simp [e02, path012Fin3] at hval
      · rfl
    have hterm1 :
        (if h : (path012Fin3.val.deleteAt 1).IsRegular then
          (-1 : ℝ) ^ (1 : ℕ) • regBasisElem ℝ ⟨path012Fin3.val.deleteAt 1, h⟩
        else 0) e02 = -1 := by
      have hr1 : (path012Fin3.val.deleteAt 1).IsRegular := by
        rw [ElementaryPath.isRegular_iff]; intro k; fin_cases k; simp [path012Fin3]
      split_ifs
      have heq1 : (⟨path012Fin3.val.deleteAt 1, hr1⟩ : RegularPath (Fin 3) 1) = e02 := by
        apply RegularPath.ext; intro k; fin_cases k <;> simp [e02, path012Fin3]
      rw [heq1, smul_apply, regBasisElem_self]; norm_num
    have hterm2 :
        (if h : (path012Fin3.val.deleteAt 2).IsRegular then
          (-1 : ℝ) ^ (2 : ℕ) • regBasisElem ℝ ⟨path012Fin3.val.deleteAt 2, h⟩
        else 0) e02 = 0 := by
      split_ifs with h2
      · rw [smul_apply, regBasisElem_of_ne]
        · simp
        · intro heq; have hval := congrArg (fun x : RegularPath (Fin 3) 1 ↦ x.val 1) heq
          simp only [e02, ElementaryPath.deleteAt_apply, RegularPath.pair_coe,
            ElementaryPath.pair_one, path012Fin3] at hval; revert hval; decide
      · rfl
    rw [hterm0, hterm1, hterm2] at hbd0
    have hc : v path012Fin3 = 0 := by norm_num at hbd0; exact hbd0
    rw [hv_eq, hc, zero_smul]; exact Submodule.zero_mem _
  have hne_bot : P.allowedSubmodule ℝ 2 ≠ ⊥ := by
    intro h; have hmem := P.regBasisElem_mem_allowedSubmodule (R := ℝ) hall
    rw [h, Submodule.mem_bot] at hmem
    have := congrArg (fun f : RegularPathSpace ℝ (Fin 3) 2 ↦ f path012Fin3) hmem; simp at this
  exact ⟨⟨path012Fin3, hall⟩, hbot,
    lt_of_le_of_ne (P.invariantSubmodule_le_allowedSubmodule ℝ 2) (hbot.trans_ne hne_bot.symm)⟩

/-- Adding `0 → 2` in `transitiveTriangleFin3` makes $\Omega_2 = \mathcal{A}_2$ one-dimensional
over `ℝ`. -/
theorem finrank_invariantSubmodule_two_transitiveTriangleFin3 :
    let P := transitiveTriangleFin3.pathComplex isLoopless_transitiveTriangleFin3
    P.invariantSubmodule ℝ 2 = P.allowedSubmodule ℝ 2 ∧
      Module.finrank ℝ (P.invariantSubmodule ℝ 2) = 1 := by
  dsimp only
  let P := transitiveTriangleFin3.pathComplex isLoopless_transitiveTriangleFin3
  have hall_eq : P.allowed 2 = {path012Fin3} := by
    ext γ; rw [Digraph.mem_pathComplex_allowed_iff, Set.mem_singleton_iff]; refine ⟨?_, ?_⟩
    · intro h
      have h0 : (γ.val 0).val < (γ.val 1).val := h 0
      have h1 : (γ.val 1).val < (γ.val 2).val := h 1
      have h2 := (γ.val 2).isLt
      apply RegularPath.ext; intro k; fin_cases k <;> ext <;> simp [path012Fin3] <;> omega
    · rintro rfl k; fin_cases k <;> decide
  have hinv : P.invariantSubmodule ℝ 2 = P.allowedSubmodule ℝ 2 := by
    refine le_antisymm (P.invariantSubmodule_le_allowedSubmodule ℝ 2) ?_
    rw [PathComplex.allowedSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨γ, hγ, rfl⟩; rw [hall_eq, Set.mem_singleton_iff] at hγ; subst hγ
    change regBasisElem ℝ path012Fin3 ∈ P.invariantSubmodule ℝ (1 + 1)
    rw [PathComplex.mem_invariantSubmodule_succ]
    refine ⟨P.regBasisElem_mem_allowedSubmodule (by rw [hall_eq]; rfl), ?_⟩
    rw [regularBoundary_regBasisElem]; refine Submodule.sum_mem _ fun q _ ↦ ?_
    split_ifs with hr
    · refine Submodule.smul_mem _ _ (P.regBasisElem_mem_allowedSubmodule ?_)
      rw [Digraph.mem_pathComplex_allowed_iff]; intro k
      fin_cases q <;> fin_cases k <;>
        simp only [ElementaryPath.deleteAt_apply, transitiveTriangleFin3, path012Fin3] <;> decide
    · exact Submodule.zero_mem _
  refine ⟨hinv, ?_⟩; rw [hinv, PathComplex.finrank_allowedSubmodule, hall_eq]; simp

end FinThreeWitnesses
end PathHomology
