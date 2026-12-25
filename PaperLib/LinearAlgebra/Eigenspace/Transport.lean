module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Artinian.Defs
public import TauCeti.LinearAlgebra.End.Split

import PaperLib.LinearAlgebra.Eigenspace.Fitting
import Mathlib.RingTheory.Artinian.Module
public import TauCeti.LinearAlgebra.End.Prod

/-!
# Transport of Generalized Eigenspaces, Products, Direct Sums, Split Extensions, and Quotients

This module develops functorial transport of generalized eigenspaces and generalized eigenranges
across intertwining linear isomorphisms, binary products, direct sums, direct products, split
surjection extensions, and invariant submodules and quotients:
1. **Intertwining isomorphisms and conjugation**: extending
   `TauCeti.LinearAlgebra.Eigenspace.Transport` to arbitrary index `k : ℕ∞` for both
   `genEigenspace` and `genEigenrange`, packaging `genEigenspaceEquivOfIntertwine` and conjugation
   (`e.conj f`), and proving invariance of `HasUnifEigenvalue`, chain equalities, and Noetherian
   `maxUnifEigenspaceIndex`.
2. **Products, direct sums, infinite products, and split extensions**: complementing
   `TauCeti.LinearAlgebra.End.Prod` and `TauCeti.LinearAlgebra.End.Split` with binary-product
   identities, arbitrary-index direct-sum equivalences `genEigenspaceDirectSumEquiv` without
   decidable index equality, finite-index infinite-product commutation `genEigenspace_pi_nat`
   contrasted with a sharpness counterexample at `k = ⊤` on `ℕ → ℚ[X]`, and explicit equivalences
   for `LinearMap.splitEnd π σ h f` both for `IsUnit (1 - μ)` and at `μ = 1` (`1 ≤ k`).
3. **Exactness on invariant submodules and quotients**: quotient pushforward inclusions at
   arbitrary `k : ℕ∞`, surjectivity `map_mkQ_maxGenEigenspace_eq` and canonical quotient
   isomorphism `quotientMaxGenEigenspaceEquiv` on Noetherian and Artinian modules (including all
   finite-dimensional vector spaces without splitness assumptions), dimension additivity
   `finrank_maxGenEigenspace_eq_add`, eigenvalue dichotomy `hasEigenvalue_iff_restrict_or_mapQ`,
   and a Jordan-block witness on `ℚ × ℚ` contrasting `k = ⊤` surjectivity with `k = 1` failure.

## Main declarations

- `Module.End.genEigenspace_eq_comap_of_intertwine`, `Module.End.genEigenspaceEquivOfIntertwine`,
  `Module.End.genEigenspace_conj`, `Module.End.genEigenrange_conj`,
  `Module.End.genEigenspaceConjEquiv`, `Module.End.maxUnifEigenspaceIndex_conj`: intertwining
  equivalences and conjugation invariance.
- `Module.End.genEigenspace_prodMap`, `Module.End.genEigenrange_prodMap`,
  `Module.End.genEigenspaceProdEquiv`, `Module.End.genEigenspace_directSum_lmap`,
  `Module.End.genEigenspaceDirectSumEquiv`, `Module.End.genEigenspace_pi_nat`,
  `Module.End.notMem_maxGenEigenspace_pi_derivative`: products, direct sums, and infinite products.
- `Module.End.genEigenspaceSplitEndEquiv`, `Module.End.genEigenspaceSplitEndOneEquiv`: split
  surjection extensions `LinearMap.splitEnd π σ h f`.
- `Module.End.map_mkQ_maxGenEigenspace_eq`, `Module.End.quotientMaxGenEigenspaceEquiv`,
  `Module.End.finrank_maxGenEigenspace_eq_add`, `Module.End.hasEigenvalue_iff_restrict_or_mapQ`,
  `Module.End.map_mkQ_eigenspace_inl_comp_snd_ne`: invariant quotients and sharpness at `k = 1`.
-/

public section

namespace Module.End

open scoped DirectSum

section IntertwineAndConj

variable {R U W Z : Type*} [CommRing R]
  [AddCommGroup U] [Module R U] [AddCommGroup W] [Module R W] [AddCommGroup Z] [Module R Z]

private lemma apply_sub_smul_pow_of_intertwine {F : Type*} [FunLike F U W] [LinearMapClass F R U W]
    {φ : F} {f : End R U} {g : End R W} (h : ∀ x, φ (f x) = g (φ x)) (μ : R) (m : ℕ) (x : U) :
    φ (((f - μ • (1 : End R U)) ^ m) x) = ((g - μ • (1 : End R W)) ^ m) (φ x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_apply_eq_comp,
      LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, map_sub, map_smul, h, ih,
      LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]

/-- If an $R$-linear equivalence $e : U \simeq_R W$ intertwines $f \in \mathrm{End}_R(U)$ and
$g \in \mathrm{End}_R(W)$, then $E_\mu^k(f) = e^{-1}(E_\mu^k(g))$ for every $\mu \in R$ and
$k \in \mathbb{N} \cup \{\infty\}$. -/
theorem genEigenspace_eq_comap_of_intertwine {e : U ≃ₗ[R] W} {f : End R U} {g : End R W}
    (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) :
    f.genEigenspace μ k = (g.genEigenspace μ k).comap e.toLinearMap := by
  ext x
  simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mem_genEigenspace, LinearMap.mem_ker]
  refine ⟨fun ⟨l, hlk, hxl⟩ ↦ ⟨l, hlk, ?_⟩, fun ⟨l, hlk, hxl⟩ ↦ ⟨l, hlk, ?_⟩⟩
  · rw [← apply_sub_smul_pow_of_intertwine h μ l x, hxl, map_zero]
  · refine e.injective ?_
    rw [apply_sub_smul_pow_of_intertwine h μ l x, hxl, map_zero]

/-- If an $R$-linear equivalence $e : U \simeq_R W$ intertwines $f \in \mathrm{End}_R(U)$ and
$g \in \mathrm{End}_R(W)$, then $e(E_\mu^k(f)) = E_\mu^k(g)$ for every $\mu \in R$ and
$k \in \mathbb{N} \cup \{\infty\}$. -/
theorem map_genEigenspace_eq_of_intertwine {e : U ≃ₗ[R] W} {f : End R U} {g : End R W}
    (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) :
    (f.genEigenspace μ k).map e.toLinearMap = g.genEigenspace μ k := by
  rw [genEigenspace_eq_comap_of_intertwine h μ k, Submodule.map_comap_eq_self (by simp)]

/-- If an $R$-linear equivalence $e : U \simeq_R W$ intertwines $f \in \mathrm{End}_R(U)$ and
$g \in \mathrm{End}_R(W)$, then $R_\mu^k(f) = e^{-1}(R_\mu^k(g))$ for every $\mu \in R$ and
$k \in \mathbb{N} \cup \{\infty\}$. -/
theorem genEigenrange_eq_comap_of_intertwine {e : U ≃ₗ[R] W} {f : End R U} {g : End R W}
    (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) :
    f.genEigenrange μ k = (g.genEigenrange μ k).comap e.toLinearMap := by
  ext x
  simp only [Submodule.mem_comap, LinearEquiv.coe_toLinearMap, mem_genEigenrange,
      LinearMap.mem_range]
  refine ⟨fun hx l hlk ↦ ?_, fun hx l hlk ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hx l hlk
    exact ⟨e u, (apply_sub_smul_pow_of_intertwine h μ l u).symm⟩
  · obtain ⟨y, hy⟩ := hx l hlk
    refine ⟨e.symm y, e.injective ?_⟩
    rw [apply_sub_smul_pow_of_intertwine h μ l (e.symm y), e.apply_symm_apply, hy]

/-- If an $R$-linear equivalence $e : U \simeq_R W$ intertwines $f \in \mathrm{End}_R(U)$ and
$g \in \mathrm{End}_R(W)$, then $e(R_\mu^k(f)) = R_\mu^k(g)$ for every $\mu \in R$ and
$k \in \mathbb{N} \cup \{\infty\}$. -/
theorem map_genEigenrange_eq_of_intertwine {e : U ≃ₗ[R] W} {f : End R U} {g : End R W}
    (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) :
    (f.genEigenrange μ k).map e.toLinearMap = g.genEigenrange μ k := by
  rw [genEigenrange_eq_comap_of_intertwine h μ k, Submodule.map_comap_eq_self (by simp)]

/-- An intertwining $R$-linear equivalence $e : U \simeq_R W$ restricts to an explicit $R$-linear
equivalence $E_\mu^k(f) \simeq_R E_\mu^k(g)$ at every scalar $\mu \in R$ and index
$k \in \mathbb{N} \cup \{\infty\}$. -/
def genEigenspaceEquivOfIntertwine (e : U ≃ₗ[R] W) {f : End R U} {g : End R W}
    (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) :
    f.genEigenspace μ k ≃ₗ[R] g.genEigenspace μ k :=
  LinearEquiv.ofLinearMap
    (e.toLinearMap.restrict fun x hx ↦
      mapsTo_genEigenspace_of_comp e.toLinearMap (LinearMap.ext fun u ↦ (h u).symm) μ k hx)
    (e.symm.toLinearMap.restrict fun y hy ↦
      mapsTo_genEigenspace_of_comp e.symm.toLinearMap
        (LinearMap.ext fun v ↦ e.injective (by simp [h])) μ k hy)
    (by ext y; simp)
    (by ext x; simp)

/-- Definitional unfolding of `genEigenspaceEquivOfIntertwine`. -/
theorem genEigenspaceEquivOfIntertwine_def (e : U ≃ₗ[R] W) {f : End R U} {g : End R W}
    (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) :
    (genEigenspaceEquivOfIntertwine e h μ k :
        f.genEigenspace μ k → g.genEigenspace μ k) =
      e.toLinearMap.restrict fun _ hx ↦
        mapsTo_genEigenspace_of_comp e.toLinearMap
          (LinearMap.ext fun u ↦ (h u).symm) μ k hx := by rfl

/-- Forward evaluation of `genEigenspaceEquivOfIntertwine` applies `e`. -/
@[simp, grind =]
theorem coe_genEigenspaceEquivOfIntertwine_apply (e : U ≃ₗ[R] W) {f : End R U} {g : End R W}
    (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) (x : f.genEigenspace μ k) :
    (genEigenspaceEquivOfIntertwine e h μ k x : W) = e x := by rfl

/-- Inverse evaluation of `genEigenspaceEquivOfIntertwine` applies `e.symm`. -/
@[simp, grind =]
theorem coe_genEigenspaceEquivOfIntertwine_symm_apply (e : U ≃ₗ[R] W) {f : End R U} {g : End R W}
    (h : ∀ x, e (f x) = g (e x)) (μ : R) (k : ℕ∞) (y : g.genEigenspace μ k) :
    ((genEigenspaceEquivOfIntertwine e h μ k).symm y : U) = e.symm y := by rfl

/-- Restricting the identity equivalence along `f` yields the identity equivalence on
`f.genEigenspace μ k`. -/
@[simp]
theorem genEigenspaceEquivOfIntertwine_refl (f : End R U) (μ : R) (k : ℕ∞) :
    genEigenspaceEquivOfIntertwine (LinearEquiv.refl R U) (f := f) (g := f) (fun _ ↦ rfl) μ k =
      LinearEquiv.refl R (f.genEigenspace μ k) := by ext; rfl

/-- Composition of intertwining equivalences commutes with restricting to generalized
eigenspaces. -/
theorem genEigenspaceEquivOfIntertwine_trans (e₁ : U ≃ₗ[R] W) (e₂ : W ≃ₗ[R] Z)
    {f : End R U} {g : End R W} {q : End R Z}
    (h₁ : ∀ x, e₁ (f x) = g (e₁ x)) (h₂ : ∀ y, e₂ (g y) = q (e₂ y)) (μ : R) (k : ℕ∞) :
    (genEigenspaceEquivOfIntertwine e₁ h₁ μ k).trans
        (genEigenspaceEquivOfIntertwine e₂ h₂ μ k) =
      genEigenspaceEquivOfIntertwine (e₁.trans e₂) (f := f) (g := q)
        (fun x ↦ by simp [h₁, h₂]) μ k := by ext; rfl

/-- Conjugating an endomorphism $f \in \mathrm{End}_R(U)$ by $e : U \simeq_R W$ transports its
generalized $\mu$-eigenspace $E_\mu^k(f)$ to $e(E_\mu^k(f))$ for every $k \in \mathbb{N} \cup
\{\infty\}$. -/
@[simp]
theorem genEigenspace_conj (e : U ≃ₗ[R] W) (f : End R U) (μ : R) (k : ℕ∞) :
    (e.conj f).genEigenspace μ k = (f.genEigenspace μ k).map e.toLinearMap :=
  (map_genEigenspace_eq_of_intertwine (e := e) (f := f) (g := e.conj f)
    (fun x ↦ by simp) μ k).symm

/-- Conjugating $f \in \mathrm{End}_R(U)$ by $e : U \simeq_R W$ transports its $\mu$-eigenspace
$E_\mu^1(f)$ to $e(E_\mu^1(f))$. -/
theorem eigenspace_conj (e : U ≃ₗ[R] W) (f : End R U) (μ : R) :
    (e.conj f).eigenspace μ = (f.eigenspace μ).map e.toLinearMap :=
  genEigenspace_conj e f μ 1

/-- Conjugating $f \in \mathrm{End}_R(U)$ by $e : U \simeq_R W$ transports its maximal generalized
$\mu$-eigenspace $E_\mu^\infty(f)$ to $e(E_\mu^\infty(f))$. -/
theorem maxGenEigenspace_conj (e : U ≃ₗ[R] W) (f : End R U) (μ : R) :
    (e.conj f).maxGenEigenspace μ = (f.maxGenEigenspace μ).map e.toLinearMap :=
  genEigenspace_conj e f μ ⊤

/-- Conjugating $f \in \mathrm{End}_R(U)$ by $e : U \simeq_R W$ transports its generalized
$\mu$-eigenrange $R_\mu^k(f)$ to $e(R_\mu^k(f))$ for every $k \in \mathbb{N} \cup \{\infty\}$. -/
@[simp]
theorem genEigenrange_conj (e : U ≃ₗ[R] W) (f : End R U) (μ : R) (k : ℕ∞) :
    (e.conj f).genEigenrange μ k = (f.genEigenrange μ k).map e.toLinearMap :=
  (map_genEigenrange_eq_of_intertwine (e := e) (f := f) (g := e.conj f)
    (fun x ↦ by simp) μ k).symm

/-- Explicit $R$-linear equivalence $E_\mu^k(f) \simeq_R E_\mu^k(e \circ f \circ e^{-1})$ induced
by conjugation along $e : U \simeq_R W$. -/
def genEigenspaceConjEquiv (e : U ≃ₗ[R] W) (f : End R U) (μ : R) (k : ℕ∞) :
    f.genEigenspace μ k ≃ₗ[R] (e.conj f).genEigenspace μ k :=
  genEigenspaceEquivOfIntertwine e (f := f) (g := e.conj f) (fun x ↦ by simp) μ k

/-- Definitional unfolding of `genEigenspaceConjEquiv`. -/
theorem genEigenspaceConjEquiv_def (e : U ≃ₗ[R] W) (f : End R U) (μ : R) (k : ℕ∞) :
    genEigenspaceConjEquiv e f μ k =
      genEigenspaceEquivOfIntertwine e (f := f) (g := e.conj f) (fun x ↦ by simp) μ k := by rfl

/-- Forward evaluation of `genEigenspaceConjEquiv` applies `e`. -/
@[simp, grind =]
theorem coe_genEigenspaceConjEquiv_apply (e : U ≃ₗ[R] W) (f : End R U) (μ : R) (k : ℕ∞)
    (x : f.genEigenspace μ k) :
    (genEigenspaceConjEquiv e f μ k x : W) = e x := by rfl

/-- Inverse evaluation of `genEigenspaceConjEquiv` applies `e.symm`. -/
@[simp, grind =]
theorem coe_genEigenspaceConjEquiv_symm_apply (e : U ≃ₗ[R] W) (f : End R U) (μ : R) (k : ℕ∞)
    (y : (e.conj f).genEigenspace μ k) :
    ((genEigenspaceConjEquiv e f μ k).symm y : U) = e.symm y := by rfl

/-- Conjugation by an $R$-linear equivalence preserves uniform generalized eigenvalues at every
index $k \in \mathbb{N} \cup \{\infty\}$. -/
@[simp]
theorem hasUnifEigenvalue_conj_iff (e : U ≃ₗ[R] W) (f : End R U) (μ : R) (k : ℕ∞) :
    (e.conj f).HasUnifEigenvalue μ k ↔ f.HasUnifEigenvalue μ k := by
  rw [HasUnifEigenvalue, HasUnifEigenvalue, genEigenspace_conj,
    ← (Submodule.map_injective_of_injective e.injective).ne_iff, Submodule.map_bot]

/-- Conjugation by an $R$-linear equivalence preserves eigenvalues. -/
theorem hasEigenvalue_conj_iff (e : U ≃ₗ[R] W) (f : End R U) (μ : R) :
    (e.conj f).HasEigenvalue μ ↔ f.HasEigenvalue μ :=
  hasUnifEigenvalue_conj_iff e f μ 1

/-- Conjugation by an $R$-linear equivalence preserves equality of generalized eigenspaces across
any two exponents $k, l \in \mathbb{N} \cup \{\infty\}$. -/
theorem genEigenspace_conj_eq_iff (e : U ≃ₗ[R] W) (f : End R U) (μ : R) (k l : ℕ∞) :
    (e.conj f).genEigenspace μ k = (e.conj f).genEigenspace μ l ↔
      f.genEigenspace μ k = f.genEigenspace μ l := by
  rw [genEigenspace_conj, genEigenspace_conj,
    (Submodule.map_injective_of_injective e.injective).eq_iff]

private lemma maxUnifEigenspaceIndex_le_of_eq_top {M : Type*} [AddCommGroup M] [Module R M]
    {f : End R M} {μ : R} {k : ℕ} (hk : f.genEigenspace μ k = f.genEigenspace μ ⊤) :
    f.maxUnifEigenspaceIndex μ ≤ k := by
  refine Nat.sInf_le fun m hm ↦ le_antisymm ?_ ?_
  · exact (f.genEigenspace μ).monotone (WithTop.coeOrderHom.monotone hm)
  · change f.genEigenspace μ m ≤ f.genEigenspace μ k
    rw [hk]
    exact (f.genEigenspace μ).monotone le_top

/-- Over a Noetherian $R$-module $U$, conjugation along $e : U \simeq_R W$ preserves the
generalized-eigenspace stabilization index `maxUnifEigenspaceIndex`. -/
theorem maxUnifEigenspaceIndex_conj [IsNoetherian R U] (e : U ≃ₗ[R] W) (f : End R U) (μ : R) :
    (e.conj f).maxUnifEigenspaceIndex μ = f.maxUnifEigenspaceIndex μ := by
  let _ : IsNoetherian R W := isNoetherian_of_linearEquiv e
  refine le_antisymm ?_ ?_
  · refine maxUnifEigenspaceIndex_le_of_eq_top ?_
    rw [genEigenspace_conj_eq_iff, ← genEigenspace_top_eq_maxUnifEigenspaceIndex]
  · refine maxUnifEigenspaceIndex_le_of_eq_top ?_
    rw [← genEigenspace_conj_eq_iff e, ← genEigenspace_top_eq_maxUnifEigenspaceIndex]

end IntertwineAndConj

section ProdAndDirectSum

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

private lemma prodMap_sub_smul_pow (f : End R M) (g : End R N) (μ : R) (m : ℕ) :
    ((f.prodMap g : End R (M × N)) - μ • (1 : End R (M × N))) ^ m =
      ((f - μ • (1 : End R M)) ^ m).prodMap ((g - μ • (1 : End R N)) ^ m) := by
  induction m with
  | zero => ext <;> simp
  | succ m ih => ext <;> simp [pow_succ', ih]

/-- For endomorphisms $f \in \mathrm{End}_R(M)$ and $g \in \mathrm{End}_R(N)$, the generalized
$\mu$-eigenspace of $f \times g$ at index $k \in \mathbb{N} \cup \{\infty\}$ is
$E_\mu^k(f) \times E_\mu^k(g)$. -/
@[simp]
theorem genEigenspace_prodMap (f : End R M) (g : End R N) (μ : R) (k : ℕ∞) :
    genEigenspace (f.prodMap g) μ k = (f.genEigenspace μ k).prod (g.genEigenspace μ k) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_prod, mem_genEigenspace, LinearMap.mem_ker, prodMap_sub_smul_pow,
    LinearMap.prodMap_apply, Prod.mk_eq_zero]
  refine ⟨fun ⟨l, hlk, hx, hy⟩ ↦ ⟨⟨l, hlk, hx⟩, ⟨l, hlk, hy⟩⟩, ?_⟩
  rintro ⟨⟨l₁, hl₁, hx⟩, ⟨l₂, hl₂, hy⟩⟩
  refine ⟨max l₁ l₂, by rcases max_choice l₁ l₂ with h | h <;> rw [h] <;> assumption,
    (f - μ • 1).iterateKer.monotone (le_max_left l₁ l₂) hx,
    (g - μ • 1).iterateKer.monotone (le_max_right l₁ l₂) hy⟩

/-- The maximal generalized $\mu$-eigenspace of $f \times g$ is
$E_\mu^\infty(f) \times E_\mu^\infty(g)$. -/
theorem maxGenEigenspace_prodMap (f : End R M) (g : End R N) (μ : R) :
    maxGenEigenspace (f.prodMap g) μ = (f.maxGenEigenspace μ).prod (g.maxGenEigenspace μ) :=
  genEigenspace_prodMap f g μ ⊤

/-- For endomorphisms $f \in \mathrm{End}_R(M)$ and $g \in \mathrm{End}_R(N)$, the generalized
$\mu$-eigenrange of $f \times g$ at index $k \in \mathbb{N} \cup \{\infty\}$ is
$R_\mu^k(f) \times R_\mu^k(g)$. -/
@[simp]
theorem genEigenrange_prodMap (f : End R M) (g : End R N) (μ : R) (k : ℕ∞) :
    genEigenrange (f.prodMap g) μ k = (f.genEigenrange μ k).prod (g.genEigenrange μ k) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_prod, mem_genEigenrange, prodMap_sub_smul_pow, LinearMap.mem_range,
    Prod.exists, LinearMap.prodMap_apply, Prod.mk.injEq]
  refine ⟨fun h ↦ ⟨fun l hl ↦ ?_, fun l hl ↦ ?_⟩, fun ⟨hx, hy⟩ l hl ↦ ?_⟩
  · obtain ⟨a, _, ha, -⟩ := h l hl
    exact ⟨a, ha⟩
  · obtain ⟨_, b, -, hb⟩ := h l hl
    exact ⟨b, hb⟩
  · obtain ⟨a, ha⟩ := hx l hl
    obtain ⟨b, hb⟩ := hy l hl
    exact ⟨a, b, ha, hb⟩

/-- Bundled $R$-linear equivalence $E_\mu^k(f \times g) \simeq_R E_\mu^k(f) \times E_\mu^k(g)$. -/
def genEigenspaceProdEquiv (f : End R M) (g : End R N) (μ : R) (k : ℕ∞) :
    genEigenspace (f.prodMap g) μ k ≃ₗ[R] f.genEigenspace μ k × g.genEigenspace μ k where
  toFun z := (⟨z.val.1, ((SetLike.ext_iff.mp
      (genEigenspace_prodMap f g μ k) z.val).mp z.property).1⟩,
    ⟨z.val.2, ((SetLike.ext_iff.mp (genEigenspace_prodMap f g μ k) z.val).mp z.property).2⟩)
  invFun p := ⟨(p.1.val, p.2.val),
      (genEigenspace_prodMap f g μ k).symm ▸ ⟨p.1.property, p.2.property⟩⟩
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `genEigenspaceProdEquiv`. -/
theorem genEigenspaceProdEquiv_def (f : End R M) (g : End R N) (μ : R) (k : ℕ∞) :
    (genEigenspaceProdEquiv f g μ k :
        genEigenspace (f.prodMap g) μ k → f.genEigenspace μ k × g.genEigenspace μ k) =
      fun z ↦ (⟨z.val.1, ((SetLike.ext_iff.mp
          (genEigenspace_prodMap f g μ k) z.val).mp z.property).1⟩,
        ⟨z.val.2, ((SetLike.ext_iff.mp
            (genEigenspace_prodMap f g μ k) z.val).mp z.property).2⟩) := by rfl

/-- Componentwise evaluation of `genEigenspaceProdEquiv`. -/
@[simp, grind =]
theorem genEigenspaceProdEquiv_apply (f : End R M) (g : End R N) (μ : R) (k : ℕ∞)
    (z : genEigenspace (f.prodMap g) μ k) :
    genEigenspaceProdEquiv f g μ k z =
      (⟨z.val.1, ((SetLike.ext_iff.mp (genEigenspace_prodMap f g μ k) z.val).mp z.property).1⟩,
        ⟨z.val.2, ((SetLike.ext_iff.mp
            (genEigenspace_prodMap f g μ k) z.val).mp z.property).2⟩) := by rfl

/-- Inverse evaluation of `genEigenspaceProdEquiv` in `M × N`. -/
@[simp, grind =]
theorem coe_genEigenspaceProdEquiv_symm_apply (f : End R M) (g : End R N) (μ : R) (k : ℕ∞)
    (p : f.genEigenspace μ k × g.genEigenspace μ k) :
    ((genEigenspaceProdEquiv f g μ k).symm p : M × N) = (p.1.val, p.2.val) := by rfl

/-- A scalar $\mu \in R$ is a uniform generalized eigenvalue of $f \times g$ at index $k \in
\mathbb{N} \cup \{\infty\}$ if and only if $\mu$ is one of $f$ or of $g$. -/
@[simp]
theorem hasUnifEigenvalue_prodMap_iff (f : End R M) (g : End R N) (μ : R) (k : ℕ∞) :
    HasUnifEigenvalue (f.prodMap g) μ k ↔
      f.HasUnifEigenvalue μ k ∨ g.HasUnifEigenvalue μ k := by
  simp only [HasUnifEigenvalue, genEigenspace_prodMap, Submodule.ne_bot_iff, Submodule.mem_prod,
    Prod.exists, ne_eq, Prod.mk_eq_zero, not_and_or]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, hne⟩ ↦ hne.imp (fun ha0 ↦ ⟨a, ha, ha0⟩) (fun hb0 ↦ ⟨b, hb, hb0⟩),
    fun h ↦ h.elim (fun ⟨a, ha, ha0⟩ ↦ ⟨a, 0, ⟨ha, zero_mem _⟩, Or.inl ha0⟩)
      (fun ⟨b, hb, hb0⟩ ↦ ⟨0, b, ⟨zero_mem _, hb⟩, Or.inr hb0⟩)⟩

/-- A scalar $\mu \in R$ is an eigenvalue of $f \times g$ if and only if $\mu$ is an eigenvalue of
$f$ or of $g$. -/
theorem hasEigenvalue_prodMap_iff (f : End R M) (g : End R N) (μ : R) :
    HasEigenvalue (f.prodMap g) μ ↔ f.HasEigenvalue μ ∨ g.HasEigenvalue μ :=
  hasUnifEigenvalue_prodMap_iff f g μ 1

end ProdAndDirectSum

section DirectSumAndPi

variable {R ι : Type*} [CommRing R] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

private lemma directSum_lmap_sub_smul_pow_apply (f : ∀ i : ι, End R (M i)) (μ : R) (m : ℕ)
    (x : ⨁ i, M i) (i : ι) :
    (((DirectSum.lmap f - μ • (1 : End R (⨁ j, M j))) ^ m) x) i =
      (((f i - μ • (1 : End R (M i))) ^ m) (x i)) := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ', mul_apply_eq_comp, ih, DirectSum.smul_apply]

/-- For a family of endomorphisms $f_i \in \mathrm{End}_R(M_i)$ ($i \in \iota$) and any
$k \in \mathbb{N} \cup \{\infty\}$, an element $x \in \bigoplus_{i \in \iota} M_i$ belongs to
$E_\mu^k(\bigoplus_i f_i)$ if and only if every coordinate $x_i$ belongs to $E_\mu^k(f_i)$. -/
theorem genEigenspace_directSum_lmap (f : ∀ i : ι, End R (M i)) (μ : R) (k : ℕ∞) :
    genEigenspace (DirectSum.lmap f) μ k =
      (Submodule.pi Set.univ fun i ↦ (f i).genEigenspace μ k).comap
        (DirectSum.coeFnLinearMap (R := R) (M := M)) := by
  ext x
  simp only [Submodule.mem_comap, DirectSum.coeFnLinearMap_apply, Submodule.mem_pi, Set.mem_univ,
    forall_true_left, mem_genEigenspace, LinearMap.mem_ker]
  refine ⟨fun ⟨m, hmk, hx⟩ i ↦ ⟨m, hmk, ?_⟩, fun hx ↦ ?_⟩
  · rw [← directSum_lmap_sub_smul_pow_apply f μ m x i, hx, DirectSum.zero_apply]
  · classical
    choose m hmk hm using hx
    refine ⟨x.support.sup m, ?_, ?_⟩
    · refine WithTop.coe_le_iff.mpr fun n hn ↦ ?_
      subst hn
      exact Finset.sup_le fun i _ ↦ Nat.cast_le.mp (hmk i)
    · ext i
      rw [DirectSum.zero_apply, directSum_lmap_sub_smul_pow_apply]
      by_cases hi : i ∈ x.support
      · exact (f i - μ • 1).iterateKer.monotone (Finset.le_sup hi) (hm i)
      · rw [DFinsupp.notMem_support_iff.mp hi, map_zero]

/-- Under `[DecidableEq ι]`, `DirectSum.of M i x` belongs to
`genEigenspace (DirectSum.lmap f) μ k` whenever `x ∈ (f i).genEigenspace μ k`. -/
theorem of_mem_genEigenspace_directSum_lmap [DecidableEq ι] (f : ∀ i : ι, End R (M i))
    (μ : R) (k : ℕ∞) (i : ι) (x : (f i).genEigenspace μ k) :
    DirectSum.of M i (x : M i) ∈ genEigenspace (DirectSum.lmap f) μ k := by
  rw [genEigenspace_directSum_lmap]
  intro j _
  rcases eq_or_ne j i with rfl | hji
  · simp
  · simp [DirectSum.of_eq_of_ne i j _ hji]

private def directSumGenEigenspaceIncl (f : ∀ i : ι, End R (M i)) (μ : R) (k : ℕ∞) :
    (⨁ i, (f i).genEigenspace μ k) →ₗ[R] genEigenspace (DirectSum.lmap f) μ k :=
  (DirectSum.lmap fun i ↦ ((f i).genEigenspace μ k).subtype).codRestrict
    (genEigenspace (DirectSum.lmap f) μ k) fun y ↦ by
      rw [genEigenspace_directSum_lmap]
      intro i _
      exact (y i).property

private lemma bijective_directSumGenEigenspaceIncl (f : ∀ i : ι, End R (M i)) (μ : R) (k : ℕ∞) :
    Function.Bijective (directSumGenEigenspaceIncl f μ k) := by
  refine ⟨fun y₁ y₂ h ↦ ((DirectSum.lmap_injective _).mpr fun _ ↦ Subtype.val_injective)
    (congrArg Subtype.val h), fun z ↦ ?_⟩
  have hz : (z : ⨁ i, M i) ∈
      LinearMap.range (DirectSum.lmap fun i ↦ ((f i).genEigenspace μ k).subtype) := by
    rw [DirectSum.range_lmap]
    intro i _
    dsimp only
    rw [Submodule.range_subtype]
    exact ((SetLike.ext_iff.mp (genEigenspace_directSum_lmap f μ k) (z : ⨁ j, M j)).mp z.property)
      i trivial
  obtain ⟨y, hy⟩ := hz
  exact ⟨y, Subtype.ext hy⟩

/-- Canonical $R$-linear isomorphism $E_\mu^k(\bigoplus_{i \in \iota} f_i) \simeq_R
\bigoplus_{i \in \iota} E_\mu^k(f_i)$ for any family $f_i \in \mathrm{End}_R(M_i)$ and any index
$k \in \mathbb{N} \cup \{\infty\}$, requiring no decidable equality on $\iota$. -/
noncomputable def genEigenspaceDirectSumEquiv (f : ∀ i : ι, End R (M i)) (μ : R) (k : ℕ∞) :
    genEigenspace (DirectSum.lmap f) μ k ≃ₗ[R] ⨁ i, (f i).genEigenspace μ k :=
  (LinearEquiv.ofBijective (directSumGenEigenspaceIncl f μ k)
    (bijective_directSumGenEigenspaceIncl f μ k)).symm

/-- Definitional unfolding of `(genEigenspaceDirectSumEquiv f μ k).symm`. -/
theorem genEigenspaceDirectSumEquiv_def (f : ∀ i : ι, End R (M i)) (μ : R) (k : ℕ∞) :
    ((genEigenspaceDirectSumEquiv f μ k).symm :
        (⨁ i, (f i).genEigenspace μ k) → genEigenspace (DirectSum.lmap f) μ k) =
      (DirectSum.lmap fun i ↦ ((f i).genEigenspace μ k).subtype).codRestrict
        (genEigenspace (DirectSum.lmap f) μ k) fun y ↦ by
          rw [genEigenspace_directSum_lmap]; exact fun i _ ↦ (y i).property := by rfl

/-- Coerced evaluation of `(genEigenspaceDirectSumEquiv f μ k).symm`. -/
@[simp, grind =]
theorem coe_genEigenspaceDirectSumEquiv_symm_apply (f : ∀ i : ι, End R (M i)) (μ : R) (k : ℕ∞)
    (y : ⨁ i, (f i).genEigenspace μ k) :
    ((genEigenspaceDirectSumEquiv f μ k).symm y : ⨁ i, M i) =
      DirectSum.lmap (fun i ↦ ((f i).genEigenspace μ k).subtype) y := by rfl

/-- Coordinatewise evaluation of `genEigenspaceDirectSumEquiv`. -/
@[simp, grind =]
theorem coe_genEigenspaceDirectSumEquiv_apply (f : ∀ i : ι, End R (M i)) (μ : R) (k : ℕ∞)
    (z : genEigenspace (DirectSum.lmap f) μ k) (i : ι) :
    ((genEigenspaceDirectSumEquiv f μ k z i : (f i).genEigenspace μ k) : M i) =
      (z : ⨁ j, M j) i := by
  have hz := congrArg (fun u : genEigenspace (DirectSum.lmap f) μ k ↦ (u : ⨁ j, M j) i)
    ((genEigenspaceDirectSumEquiv f μ k).symm_apply_apply z)
  simpa only [coe_genEigenspaceDirectSumEquiv_symm_apply, DirectSum.lmap_apply,
    Submodule.coe_subtype] using hz

/-- `genEigenspaceDirectSumEquiv` maps a single summand inclusion `DirectSum.of` to
`DirectSum.of`. -/
@[simp]
theorem genEigenspaceDirectSumEquiv_of [DecidableEq ι] (f : ∀ i : ι, End R (M i))
    (μ : R) (k : ℕ∞) (i : ι) (x : (f i).genEigenspace μ k)
    {hx : DirectSum.of M i (x : M i) ∈ genEigenspace (DirectSum.lmap f) μ k} :
    genEigenspaceDirectSumEquiv f μ k ⟨DirectSum.of M i (x : M i), hx⟩ =
      DirectSum.of (fun j ↦ (f j).genEigenspace μ k) i x := by
  apply (genEigenspaceDirectSumEquiv f μ k).symm.injective
  rw [LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  simp [DirectSum.lmap_of]

/-- `(genEigenspaceDirectSumEquiv f μ k).symm` sends `DirectSum.of` to `DirectSum.of`. -/
theorem coe_genEigenspaceDirectSumEquiv_symm_of [DecidableEq ι] (f : ∀ i : ι, End R (M i))
    (μ : R) (k : ℕ∞) (i : ι) (x : (f i).genEigenspace μ k) :
    ((genEigenspaceDirectSumEquiv f μ k).symm
      (DirectSum.of (fun j ↦ (f j).genEigenspace μ k) i x) : ⨁ j, M j) =
      DirectSum.of M i (x : M i) := by simp

private lemma pi_sub_smul_pow_apply (f : ∀ i : ι, End R (M i)) (μ : R) (m : ℕ)
    (x : ∀ i, M i) (i : ι) :
    (((LinearMap.pi fun j ↦ f j ∘ₗ LinearMap.proj j) - μ • (1 : End R (∀ j, M j))) ^ m) x i =
      (((f i - μ • (1 : End R (M i))) ^ m) (x i)) := by
  induction m with
  | zero => simp
  | succ m ih => simp [pow_succ', mul_apply_eq_comp, ih]

/-- At any finite exponent $k \in \mathbb{N}$, the generalized $\mu$-eigenspace of the
componentwise product endomorphism $\prod_{i \in \iota} f_i$ on $\prod_{i \in \iota} M_i$ equals
$\prod_{i \in \iota} E_\mu^k(f_i)$. -/
theorem genEigenspace_pi_nat (f : ∀ i : ι, End R (M i)) (μ : R) (k : ℕ) :
    genEigenspace (LinearMap.pi fun i ↦ f i ∘ₗ LinearMap.proj i) μ k =
      Submodule.pi Set.univ fun i ↦ (f i).genEigenspace μ k := by
  ext x
  simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left, mem_genEigenspace_nat,
    LinearMap.mem_ker]
  refine ⟨fun hx i ↦ ?_, fun hx ↦ ?_⟩
  · rw [← pi_sub_smul_pow_apply f μ k x i, hx, Pi.zero_apply]
  · ext i
    rw [Pi.zero_apply, pi_sub_smul_pow_apply, hx i]

/-- Every monomial $X^i \in \mathbb{Q}[X]$ ($i \in \mathbb{N}$) belongs to the maximal generalized
$0$-eigenspace of `Polynomial.derivative`. -/
theorem X_pow_mem_maxGenEigenspace_derivative (i : ℕ) :
    (Polynomial.X : Polynomial ℚ) ^ i ∈
      maxGenEigenspace (Polynomial.derivative : End ℚ (Polynomial ℚ)) 0 := by
  rw [mem_maxGenEigenspace]
  refine ⟨i + 1, ?_⟩
  rw [zero_smul, sub_zero, FunLike.coe_pow_eq_iterate]
  exact Polynomial.iterate_derivative_eq_zero
    ((Polynomial.natDegree_X_pow_le i).trans_lt (Nat.lt_succ_self i))

/-- Sharpness of direct-sum versus infinite-product commutation at $k = \infty$: on the nontrivial
product $\prod_{i \in \mathbb{N}} \mathbb{Q}[X]$ with $f_i = \frac{\mathrm{d}}{\mathrm{d}X}$, every
coordinate $X^i$ belongs to $E_0^\infty(\frac{\mathrm{d}}{\mathrm{d}X})$, yet $(X^i)_{i \in
\mathbb{N}}$ is outside $E_0^\infty(\prod_{i \in \mathbb{N}} \frac{\mathrm{d}}{\mathrm{d}X})$. -/
theorem notMem_maxGenEigenspace_pi_derivative :
    Nontrivial (∀ _ : ℕ, Polynomial ℚ) ∧
      (∀ i : ℕ, (Polynomial.X : Polynomial ℚ) ^ i ∈
        maxGenEigenspace (Polynomial.derivative : End ℚ (Polynomial ℚ)) 0) ∧
      (fun i : ℕ ↦ (Polynomial.X : Polynomial ℚ) ^ i) ∉
        maxGenEigenspace
          (LinearMap.pi fun i : ℕ ↦
            (Polynomial.derivative : End ℚ (Polynomial ℚ)) ∘ₗ LinearMap.proj i) 0 := by
  refine ⟨inferInstance, X_pow_mem_maxGenEigenspace_derivative, ?_⟩
  rw [mem_maxGenEigenspace]
  rintro ⟨m, hm⟩
  have hm_coord := congrFun hm m
  rw [Pi.zero_apply, pi_sub_smul_pow_apply, zero_smul, sub_zero, FunLike.coe_pow_eq_iterate,
    Polynomial.iterate_derivative_X_pow_eq_C_mul, Nat.sub_self, pow_zero, mul_one,
    Nat.descFactorial_self, Polynomial.C_eq_zero, Nat.cast_eq_zero] at hm_coord
  exact (Nat.factorial_ne_zero m) hm_coord

end DirectSumAndPi

section SplitExtension

variable {R M F : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup F] [Module R F]

private lemma splitEnd_apply_of_mem_ker (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = LinearMap.id)
    (f : End R M) {w : F} (hw : w ∈ LinearMap.ker π) :
    LinearMap.splitEnd π σ h f w = w := by
  rw [LinearMap.splitEnd_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, one_apply_eq_self, LinearMap.mem_ker.mp hw,
    map_zero, map_zero, zero_add, sub_zero]

private lemma splitEnd_sub_smul_pow_of_mem_ker (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) (μ : R) (m : ℕ) {w : F} (hw : w ∈ LinearMap.ker π) :
    ((LinearMap.splitEnd π σ h f - μ • (1 : End R F)) ^ m) w = (1 - μ) ^ m • w := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hw1 : w - μ • w = (1 - μ) • w := by rw [sub_smul, one_smul]
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LinearMap.sub_apply,
      splitEnd_apply_of_mem_ker π σ h f hw, LinearMap.smul_apply, one_apply_eq_self, hw1,
      smul_smul, ← pow_succ]

private lemma sub_sigma_pi_mem_ker (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = LinearMap.id)
    (z : F) :
    z - σ (π z) ∈ LinearMap.ker π := by
  rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, h, LinearMap.id_apply, sub_self]

/-- The section $\sigma : M \to F$ carries $E_\mu^k(f)$ into
$E_\mu^k(\mathrm{splitEnd}\;\pi\;\sigma\;h\;f)$ for every $\mu \in R$ and $k \in \mathbb{N} \cup
\{\infty\}$. -/
theorem sigma_mem_genEigenspace_splitEnd (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) (μ : R) (k : ℕ∞)
    {x : M} (hx : x ∈ f.genEigenspace μ k) :
    σ x ∈ (LinearMap.splitEnd π σ h f).genEigenspace μ k :=
  mapsTo_genEigenspace_of_comp σ (LinearMap.splitEnd_comp π σ h f) μ k hx

/-- The retraction $\pi : F \to M$ carries $E_\mu^k(\mathrm{splitEnd}\;\pi\;\sigma\;h\;f)$ into
$E_\mu^k(f)$ for every $\mu \in R$ and $k \in \mathbb{N} \cup \{\infty\}$. -/
theorem pi_mem_genEigenspace_of_splitEnd (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) (μ : R) (k : ℕ∞)
    {z : F} (hz : z ∈ (LinearMap.splitEnd π σ h f).genEigenspace μ k) :
    π z ∈ f.genEigenspace μ k :=
  mapsTo_genEigenspace_of_comp π (LinearMap.comp_splitEnd π σ h f).symm μ k hz

/-- When $1 - \mu \in R^\times$ is a unit, the section $\sigma : M \to F$ and retraction
$\pi : F \to M$ ($\pi \circ \sigma = \mathrm{id}_M$) restrict to mutually inverse $R$-linear
isomorphisms $E_\mu^k(f) \simeq_R E_\mu^k(\mathrm{splitEnd}\;\pi\;\sigma\;h\;f)$ for every
$k \in \mathbb{N} \cup \{\infty\}$. -/
def genEigenspaceSplitEndEquiv (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = LinearMap.id)
    (f : End R M) {μ : R} (hμ : IsUnit (1 - μ)) (k : ℕ∞) :
    f.genEigenspace μ k ≃ₗ[R] (LinearMap.splitEnd π σ h f).genEigenspace μ k :=
  LinearEquiv.ofLinearMap
    (σ.restrict fun _ hx ↦ sigma_mem_genEigenspace_splitEnd π σ h f μ k hx)
    (π.restrict fun _ hz ↦ pi_mem_genEigenspace_of_splitEnd π σ h f μ k hz)
    (by
      ext z
      have hzw : z.val - σ (π z.val) ∈ (LinearMap.splitEnd π σ h f).genEigenspace μ k :=
        Submodule.sub_mem _ z.property
          (sigma_mem_genEigenspace_splitEnd π σ h f μ k
            (pi_mem_genEigenspace_of_splitEnd π σ h f μ k z.property))
      obtain ⟨m, -, hm⟩ := mem_genEigenspace.mp hzw
      rw [LinearMap.mem_ker,
        splitEnd_sub_smul_pow_of_mem_ker π σ h f μ m (sub_sigma_pi_mem_ker π σ h z.val)] at hm
      obtain ⟨u, hu⟩ := hμ.pow m
      have hzero : z.val - σ (π z.val) = 0 := by
        rw [← hu] at hm
        have hinv := congrArg ((↑u⁻¹ : R) • ·) hm
        simpa [smul_smul] using hinv
      exact (sub_eq_zero.mp hzero).symm)
    (by ext x; exact congr($h x))

/-- Definitional unfolding of `genEigenspaceSplitEndEquiv`. -/
theorem genEigenspaceSplitEndEquiv_def (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) {μ : R} (hμ : IsUnit (1 - μ)) (k : ℕ∞) :
    (genEigenspaceSplitEndEquiv π σ h f hμ k :
        f.genEigenspace μ k → (LinearMap.splitEnd π σ h f).genEigenspace μ k) =
      σ.restrict fun _ hx ↦ sigma_mem_genEigenspace_splitEnd π σ h f μ k hx := by rfl

/-- Forward evaluation of `genEigenspaceSplitEndEquiv` applies the section `σ`. -/
@[simp, grind =]
theorem coe_genEigenspaceSplitEndEquiv_apply (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) {μ : R} (hμ : IsUnit (1 - μ)) (k : ℕ∞)
    (x : f.genEigenspace μ k) :
    (genEigenspaceSplitEndEquiv π σ h f hμ k x : F) = σ x := by rfl

/-- Inverse evaluation of `genEigenspaceSplitEndEquiv` applies the retraction `π`. -/
@[simp, grind =]
theorem coe_genEigenspaceSplitEndEquiv_symm_apply (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) {μ : R} (hμ : IsUnit (1 - μ)) (k : ℕ∞)
    (z : (LinearMap.splitEnd π σ h f).genEigenspace μ k) :
    ((genEigenspaceSplitEndEquiv π σ h f hμ k).symm z : M) = π z := by rfl

/-- At $\mu = 1$ for any $k \in \mathbb{N} \cup \{\infty\}$ with $1 \le k$, the generalized
$1$-eigenspace of `LinearMap.splitEnd π σ h f` decomposes explicitly as
$E_1^k(f) \times \ker(\pi)$ via $z \mapsto (\pi(z), z - \sigma(\pi(z)))$ with inverse
$(x, w) \mapsto \sigma(x) + w$. -/
def genEigenspaceSplitEndOneEquiv (π : F →ₗ[R] M) (σ : M →ₗ[R] F) (h : π ∘ₗ σ = LinearMap.id)
    (f : End R M) {k : ℕ∞} (hk : 1 ≤ k) :
    (LinearMap.splitEnd π σ h f).genEigenspace 1 k ≃ₗ[R]
      f.genEigenspace 1 k × LinearMap.ker π where
  toFun z :=
    (⟨π z.val, pi_mem_genEigenspace_of_splitEnd π σ h f 1 k z.property⟩,
      ⟨z.val - σ (π z.val), sub_sigma_pi_mem_ker π σ h z.val⟩)
  invFun p :=
    ⟨σ p.1.val + p.2.val, Submodule.add_mem _
      (sigma_mem_genEigenspace_splitEnd π σ h f 1 k p.1.property)
      (((LinearMap.splitEnd π σ h f).genEigenspace 1).monotone hk <| by
        rw [mem_genEigenspace_one, one_smul]
        exact splitEnd_apply_of_mem_ker π σ h f p.2.property)⟩
  left_inv z := Subtype.ext (add_sub_cancel (σ (π z.val)) z.val)
  right_inv p := by
    have hπx : π (σ p.1.val) = p.1.val := congr($h p.1.val)
    have hπw : π p.2.val = 0 := LinearMap.mem_ker.mp p.2.property
    ext <;> simp [hπx, hπw]
  map_add' _ _ := by ext <;> simp only [Submodule.coe_add, map_add, Prod.mk_add_mk]; abel
  map_smul' _ _ := by ext <;> simp [smul_sub]

/-- Definitional unfolding of `genEigenspaceSplitEndOneEquiv`. -/
theorem genEigenspaceSplitEndOneEquiv_def (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) {k : ℕ∞} (hk : 1 ≤ k) :
    (genEigenspaceSplitEndOneEquiv π σ h f hk :
        (LinearMap.splitEnd π σ h f).genEigenspace 1 k →
          f.genEigenspace 1 k × LinearMap.ker π) =
      fun z ↦
        (⟨π z.val, pi_mem_genEigenspace_of_splitEnd π σ h f 1 k z.property⟩,
          ⟨z.val - σ (π z.val), LinearMap.mem_ker.mpr <|
            (map_sub π z.val _).trans (sub_eq_zero.mpr (congr($h (π z.val))).symm)⟩) := by rfl

/-- Forward evaluation of `genEigenspaceSplitEndOneEquiv`. -/
@[simp, grind =]
theorem genEigenspaceSplitEndOneEquiv_apply (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) {k : ℕ∞} (hk : 1 ≤ k)
    (z : (LinearMap.splitEnd π σ h f).genEigenspace 1 k) :
    genEigenspaceSplitEndOneEquiv π σ h f hk z =
      (⟨π z.val, pi_mem_genEigenspace_of_splitEnd π σ h f 1 k z.property⟩,
        ⟨z.val - σ (π z.val), LinearMap.mem_ker.mpr <|
          (map_sub π z.val _).trans (sub_eq_zero.mpr (congr($h (π z.val))).symm)⟩) := by rfl

/-- Inverse evaluation of `genEigenspaceSplitEndOneEquiv` in `F`. -/
@[simp, grind =]
theorem coe_genEigenspaceSplitEndOneEquiv_symm_apply (π : F →ₗ[R] M) (σ : M →ₗ[R] F)
    (h : π ∘ₗ σ = LinearMap.id) (f : End R M) {k : ℕ∞} (hk : 1 ≤ k)
    (p : f.genEigenspace 1 k × LinearMap.ker π) :
    ((genEigenspaceSplitEndOneEquiv π σ h f hk).symm p : F) = σ p.1 + p.2 := by rfl

end SplitExtension

section InvariantQuotient

section General

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- For an $f$-invariant submodule $P \le M$, the quotient projection $q = P.\mathrm{mkQ}$ maps
$E_\mu^k(f)$ into $E_\mu^k(\bar{f})$ on $M / P$ for every $k \in \mathbb{N} \cup \{\infty\}$. -/
theorem map_mkQ_genEigenspace_le (f : End R M) {P : Submodule R M} (hP : P ≤ P.comap f)
    (μ : R) (k : ℕ∞) :
    Submodule.map P.mkQ (f.genEigenspace μ k) ≤ genEigenspace (P.mapQ P f hP) μ k :=
  map_genEigenspace_le P.mkQ (LinearMap.ext fun _ ↦ rfl) μ k

/-- The kernel of the quotient map $P.\mathrm{mkQ}$ restricted to $E_\mu^k(f)$ is
$P.\mathrm{submoduleOf}\;(E_\mu^k(f)) = \iota_{E_\mu^k(f)}^{-1}(P)$. -/
theorem ker_mkQ_comp_genEigenspace_subtype (f : End R M) (P : Submodule R M) (μ : R) (k : ℕ∞) :
    LinearMap.ker (P.mkQ.comp (f.genEigenspace μ k).subtype) =
      P.submoduleOf (f.genEigenspace μ k) := by rw [LinearMap.ker_comp, Submodule.ker_mkQ]; rfl

private lemma mkQ_sub_smul_pow (f : End R M) {P : Submodule R M} (hP : P ≤ P.comap f)
    (μ : R) (m : ℕ) (v : M) :
    (((P.mapQ P f hP : End R (M ⧸ P)) - μ • (1 : End R (M ⧸ P))) ^ m) (P.mkQ v) =
      P.mkQ (((f - μ • (1 : End R M)) ^ m) v) :=
  (apply_sub_smul_pow_of_intertwine (φ := P.mkQ) (f := f) (g := P.mapQ P f hP)
    (fun _ ↦ rfl) μ m v).symm

private lemma mapsTo_sub_smul_pow_of_le_comap {f : End R M} {P : Submodule R M}
    (hP : P ≤ P.comap f) (μ : R) (m : ℕ) :
    ∀ x ∈ P, ((f - μ • (1 : End R M)) ^ m) x ∈ P := by
  intro x hx
  induction m with
  | zero => simpa using hx
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self]
    exact P.sub_mem (hP ih) (P.smul_mem μ ih)

end General

section FiniteLength

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [IsNoetherian R M] [IsArtinian R M]

/-- On a module $M$ that is both Noetherian and Artinian over a commutative ring $R$, passing to
any $f$-invariant quotient $M \to M / P$ maps the maximal generalized $\mu$-eigenspace
$E_\mu^\infty(f)$ surjectively onto $E_\mu^\infty(\bar{f})$ for every $\mu \in R$. -/
theorem map_mkQ_maxGenEigenspace_eq (f : End R M) {P : Submodule R M} (hP : P ≤ P.comap f)
    (μ : R) :
    Submodule.map P.mkQ (f.maxGenEigenspace μ) = maxGenEigenspace (P.mapQ P f hP) μ := by
  refine le_antisymm (f.map_mkQ_genEigenspace_le hP μ ⊤) fun vq hvq ↦ ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective P vq
  change P.mkQ v ∈ maxGenEigenspace (P.mapQ P f hP) μ at hvq
  change P.mkQ v ∈ Submodule.map P.mkQ (f.maxGenEigenspace μ)
  obtain ⟨r, hr_quot⟩ := (mem_maxGenEigenspace (P.mapQ P f hP) μ (P.mkQ v)).mp hvq
  rw [mkQ_sub_smul_pow f hP μ r v] at hr_quot
  have hr_mem : ((f - μ • (1 : End R M)) ^ r) v ∈ P := by
    rw [← P.ker_mkQ, LinearMap.mem_ker]; exact hr_quot
  obtain ⟨n, hk, hr, hmax, -⟩ := f.exists_stable_genEigenspace_genEigenrange μ
  have hv_top : v ∈ f.genEigenspace μ n ⊔ f.genEigenrange μ n := by
    rw [(isCompl_genEigenspace_genEigenrange_of_stable hk hr).sup_eq_top]; exact Submodule.mem_top
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := Submodule.mem_sup.mp hv_top
  let g : End R M := f - μ • 1
  let m := max n r
  have hgm_v₀ : (g ^ m) v₀ = 0 :=
    g.iterateKer.monotone (le_max_left n r) (mem_genEigenspace_nat.mp hv₀)
  have hgm_v : (g ^ m) (v₀ + v₁) ∈ P := by
    have hsplit : m = (m - r) + r := (Nat.sub_add_cancel (le_max_right n r)).symm
    rw [hsplit, pow_add, mul_apply_eq_comp]
    exact mapsTo_sub_smul_pow_of_le_comap hP μ (m - r) _ hr_mem
  have hgm_v₁_P : (g ^ m) v₁ ∈ P := by rwa [map_add, hgm_v₀, zero_add] at hgm_v
  let Q : Submodule R M := P ⊓ f.genEigenrange μ n
  have hQ : ∀ x ∈ Q, g x ∈ Q := fun x hx ↦
    ⟨mapsTo_sub_smul_pow_of_le_comap hP μ 1 x hx.1, f.mapsTo_sub_smul_genEigenrange μ n x hx.2⟩
  let gR := g.restrict (f.mapsTo_sub_smul_genEigenrange μ n)
  have hgR_inj : Function.Injective gR :=
    (bijective_restrict_sub_smul_genEigenrange_of_stable hk hr).injective
  have hgQ_inj : Function.Injective (g.restrict hQ) := by
    intro x y hxy
    have hval : g x.val = g y.val := congrArg Subtype.val hxy
    have hR : gR ⟨x.val, (Submodule.mem_inf.mp x.property).2⟩ =
        gR ⟨y.val, (Submodule.mem_inf.mp y.property).2⟩ :=
      Subtype.ext hval
    exact Subtype.ext (by simpa using congrArg Subtype.val (hgR_inj hR))
  have hgQm_surj : Function.Surjective ((g.restrict hQ) ^ m) :=
    IsArtinian.surjective_of_injective_endomorphism _ (Module.End.iterate_injective hgQ_inj m)
  have hv₁_range_m : (g ^ m) v₁ ∈ f.genEigenrange μ n := by
    have hpow : (g ^ m) v₁ = ((gR ^ m) ⟨v₁, hv₁⟩ : M) := by rw [Module.End.pow_restrict]; rfl
    exact hpow ▸ ((gR ^ m) ⟨v₁, hv₁⟩).property
  obtain ⟨u, hu⟩ := hgQm_surj ⟨(g ^ m) v₁, hgm_v₁_P, hv₁_range_m⟩
  have huP : u.val ∈ P := (Submodule.mem_inf.mp u.property).1
  have huR : u.val ∈ f.genEigenrange μ n := (Submodule.mem_inf.mp u.property).2
  have hu_val : (g ^ m) u.val = (g ^ m) v₁ := by
    have hpowQ : (((g.restrict hQ) ^ m) u : M) = (g ^ m) u.val := by
      rw [Module.End.pow_restrict]; rfl
    exact hpowQ.symm.trans (congrArg Subtype.val hu)
  have hu_eq : (gR ^ m) ⟨u.val, huR⟩ = (gR ^ m) ⟨v₁, hv₁⟩ := by
    apply Subtype.ext
    rw [Module.End.pow_restrict]
    exact hu_val
  have hv₁_eq : u.val = v₁ := by
    simpa using congrArg Subtype.val (Module.End.iterate_injective hgR_inj m hu_eq)
  have hv₁_P : v₁ ∈ P := hv₁_eq ▸ huP
  have hmkQ_v₁ : P.mkQ v₁ = 0 := by rwa [← LinearMap.mem_ker, P.ker_mkQ]
  rw [map_add, hmkQ_v₁, add_zero]
  exact Submodule.mem_map_of_mem (hmax.symm ▸ hv₀)

private def liftQMaxGenEigenspace (f : End R M) {P : Submodule R M}
    (hP : P ≤ P.comap f) (μ : R) :
    (↥(f.maxGenEigenspace μ) ⧸ P.submoduleOf (f.maxGenEigenspace μ)) →ₗ[R]
      maxGenEigenspace (P.mapQ P f hP) μ :=
  (P.submoduleOf (f.maxGenEigenspace μ)).liftQ
    ((P.mkQ.comp (f.maxGenEigenspace μ).subtype).codRestrict
      (maxGenEigenspace (P.mapQ P f hP) μ) fun x ↦
        f.map_mkQ_genEigenspace_le hP μ ⊤ ⟨x.val, x.property, rfl⟩)
    (fun _ hx ↦ LinearMap.mem_ker.mpr (Subtype.ext ((Submodule.Quotient.mk_eq_zero P).mpr hx)))

private lemma bijective_liftQMaxGenEigenspace (f : End R M) {P : Submodule R M}
    (hP : P ≤ P.comap f) (μ : R) :
    Function.Bijective (liftQMaxGenEigenspace f hP μ) := by
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ fun x hx ↦ ?_), fun y ↦ ?_⟩
  · have hx0 : P.mkQ x.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
    rwa [← LinearMap.mem_ker, P.ker_mkQ] at hx0
  · obtain ⟨x, hx, hxy⟩ :=
      (SetLike.ext_iff.mp (f.map_mkQ_maxGenEigenspace_eq hP μ) y.val).mpr y.property
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, Subtype.ext hxy⟩

/-- On a Noetherian and Artinian $R$-module $M$, the quotient projection $P.\mathrm{mkQ}$ descends
to a canonical $R$-linear isomorphism
$E_\mu^\infty(f) / (P \cap E_\mu^\infty(f)) \simeq_R E_\mu^\infty(\bar{f})$. -/
noncomputable def quotientMaxGenEigenspaceEquiv (f : End R M) {P : Submodule R M}
    (hP : P ≤ P.comap f) (μ : R) :
    (↥(f.maxGenEigenspace μ) ⧸ P.submoduleOf (f.maxGenEigenspace μ)) ≃ₗ[R]
      maxGenEigenspace (P.mapQ P f hP) μ :=
  LinearEquiv.ofBijective (liftQMaxGenEigenspace f hP μ) (bijective_liftQMaxGenEigenspace f hP μ)

/-- Definitional unfolding of `quotientMaxGenEigenspaceEquiv`. -/
theorem quotientMaxGenEigenspaceEquiv_def (f : End R M) {P : Submodule R M}
    (hP : P ≤ P.comap f) (μ : R) :
    (f.quotientMaxGenEigenspaceEquiv hP μ :
        (↥(f.maxGenEigenspace μ) ⧸ P.submoduleOf (f.maxGenEigenspace μ)) →
          maxGenEigenspace (P.mapQ P f hP) μ) =
      (P.submoduleOf (f.maxGenEigenspace μ)).liftQ
        ((P.mkQ.comp (f.maxGenEigenspace μ).subtype).codRestrict
          (maxGenEigenspace (P.mapQ P f hP) μ) fun x ↦
            f.map_mkQ_genEigenspace_le hP μ ⊤ ⟨x.val, x.property, rfl⟩)
        (fun _ hx ↦ LinearMap.mem_ker.mpr
          (Subtype.ext ((Submodule.Quotient.mk_eq_zero P).mpr hx))) := by rfl

/-- `quotientMaxGenEigenspaceEquiv` acts on quotient classes by `P.mkQ`. -/
@[simp, grind =]
theorem coe_quotientMaxGenEigenspaceEquiv_mk (f : End R M) {P : Submodule R M}
    (hP : P ≤ P.comap f) (μ : R) (x : f.maxGenEigenspace μ) :
    (f.quotientMaxGenEigenspaceEquiv hP μ (Submodule.Quotient.mk x) : M ⧸ P) = P.mkQ x := by rfl

/-- On any Noetherian and Artinian $R$-module $M$ (including every finite-dimensional vector space
over an arbitrary field), $\mu \in R$ is an eigenvalue of $f$ if and only if $\mu$ is an eigenvalue
of $f|_P$ or of $\bar{f}$ on $M / P$. -/
theorem hasEigenvalue_iff_restrict_or_mapQ (f : End R M) {P : Submodule R M}
    (hP : P ≤ P.comap f) (μ : R) :
    f.HasEigenvalue μ ↔
      HasEigenvalue (f.restrict hP) μ ∨ HasEigenvalue (P.mapQ P f hP) μ := by
  rw [HasEigenvalue, HasEigenvalue, HasEigenvalue,
    ← hasUnifEigenvalue_iff_hasUnifEigenvalue_one (f := f) (k := ⊤) WithTop.top_pos,
    ← hasUnifEigenvalue_iff_hasUnifEigenvalue_one (f := f.restrict hP) (k := ⊤) WithTop.top_pos,
    ← hasUnifEigenvalue_iff_hasUnifEigenvalue_one (f := P.mapQ P f hP) (k := ⊤) WithTop.top_pos,
    HasUnifEigenvalue, HasUnifEigenvalue, HasUnifEigenvalue, ← not_iff_not, not_or,
    Decidable.not_not, Decidable.not_not, Decidable.not_not,
    ← (Submodule.map_injective_of_injective P.injective_subtype).eq_iff, Submodule.map_bot,
    (P.inf_genEigenspace f hP).symm]
  change f.maxGenEigenspace μ = ⊥ ↔
    P ⊓ f.maxGenEigenspace μ = ⊥ ∧ maxGenEigenspace (P.mapQ P f hP) μ = ⊥
  have hmap_bot : Submodule.map P.mkQ (f.maxGenEigenspace μ) = ⊥ ↔ f.maxGenEigenspace μ ≤ P := by
    rw [← le_bot_iff, Submodule.map_le_iff_le_comap, Submodule.comap_bot, P.ker_mkQ]
  rw [← f.map_mkQ_maxGenEigenspace_eq hP μ, hmap_bot]
  exact ⟨fun h ↦ ⟨by rw [h, inf_bot_eq], by rw [h]; exact bot_le⟩,
    fun ⟨hinf, hle⟩ ↦ inf_of_le_right hle ▸ hinf⟩

end FiniteLength

section FiniteDimensionalField

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- On a finite-dimensional vector space $V$ over an arbitrary field $K$ (with no splitness or
algebraic closure assumption), for any $f$-invariant subspace $P \le V$ and any scalar $\mu \in K$,
$\dim_K E_\mu^\infty(f) = \dim_K E_\mu^\infty(f|_P) + \dim_K E_\mu^\infty(\bar{f})$. -/
theorem finrank_maxGenEigenspace_eq_add (f : End K V) {P : Submodule K V} (hP : P ≤ P.comap f)
    (μ : K) :
    Module.finrank K (f.maxGenEigenspace μ) =
      Module.finrank K (maxGenEigenspace (f.restrict hP) μ) +
        Module.finrank K (maxGenEigenspace (P.mapQ P f hP) μ) := by
  have hquot := Submodule.finrank_quotient_add_finrank (P.submoduleOf (f.maxGenEigenspace μ))
  rw [(f.quotientMaxGenEigenspaceEquiv hP μ).finrank_eq] at hquot
  have h₁ := (Submodule.equivMapOfInjective (f.maxGenEigenspace μ).subtype
    Subtype.val_injective (P.submoduleOf (f.maxGenEigenspace μ))).finrank_eq
  have h₂ := (Submodule.equivMapOfInjective P.subtype Subtype.val_injective
    (maxGenEigenspace (f.restrict hP) μ)).finrank_eq
  have hmap :
      Submodule.map (f.maxGenEigenspace μ).subtype (P.submoduleOf (f.maxGenEigenspace μ)) =
        Submodule.map P.subtype (maxGenEigenspace (f.restrict hP) μ) := by
    rw [Submodule.submoduleOf, Submodule.map_comap_subtype, inf_comm,
      (P.inf_genEigenspace f hP).symm]
  rw [hmap, ← h₂] at h₁
  omega

end FiniteDimensionalField

section JordanSharpness

/-- The first coordinate axis $\ker(\mathrm{snd}) = \mathbb{Q} \times \{0\} \le \mathbb{Q} \times
\mathbb{Q}$ is invariant under $J = \mathrm{inl} \circ \mathrm{snd}$, $J(x_1, x_2) = (x_2, 0)$. -/
theorem ker_snd_le_comap_inl_comp_snd :
    LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) ≤
      (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).comap (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) :=
  fun _ _ ↦ by simp [LinearMap.mem_ker]

private lemma map_mkQ_eigenspace_inl_comp_snd :
    Submodule.map (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).mkQ
      (eigenspace (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) 0) = ⊥ := by
  have heig : eigenspace (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) 0 =
      LinearMap.ker (LinearMap.snd ℚ ℚ ℚ) := by ext ⟨_, _⟩; simp
  rw [heig, Submodule.mkQ_map_self]

private lemma eigenspace_mapQ_inl_comp_snd :
    eigenspace ((LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).mapQ (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ))
      (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) ker_snd_le_comap_inl_comp_snd) 0 = ⊤ := by
  rw [eq_top_iff]
  intro q _
  obtain ⟨⟨_, _⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  rw [mem_eigenspace_iff, zero_smul, Submodule.mapQ_apply, LinearMap.comp_apply,
    LinearMap.snd_apply, LinearMap.inl_apply, Submodule.Quotient.mk_eq_zero,
    LinearMap.mem_ker, LinearMap.snd_apply]

/-- Active non-vacuity witness for `map_mkQ_maxGenEigenspace_eq`: on the nontrivial quotient
$(\mathbb{Q} \times \mathbb{Q}) / \ker(\mathrm{snd})$, pushing forward $E_0^\infty(J)$ of
$J(x_1, x_2) = (x_2, 0)$ covers $\top = E_0^\infty(\bar{J})$. -/
theorem map_mkQ_maxGenEigenspace_inl_comp_snd :
    Submodule.map (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).mkQ
      (maxGenEigenspace (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) 0) = ⊤ := by
  rw [map_mkQ_maxGenEigenspace_eq _ ker_snd_le_comap_inl_comp_snd 0, eq_top_iff,
    ← eigenspace_mapQ_inl_comp_snd]
  exact genEigenspace_le_maximal _ 0 (1 : ℕ)

/-- Sharpness of exponent $k = \infty$ in quotient surjectivity: on $M = \mathbb{Q} \times
\mathbb{Q}$ with $P = \ker(\mathrm{snd})$ and $J(x_1, x_2) = (x_2, 0)$, the quotient space is
nontrivial, $q(E_0^\infty(J)) = \top$, yet $q(E_0^1(J)) = \bot \neq \top = E_0^1(\bar{J})$. -/
theorem map_mkQ_eigenspace_inl_comp_snd_ne :
    Nontrivial ((ℚ × ℚ) ⧸ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) ∧
      Submodule.map (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).mkQ
        (maxGenEigenspace (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) 0) = ⊤ ∧
      Submodule.map (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).mkQ
        (eigenspace (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) 0) = ⊥ ∧
      eigenspace ((LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).mapQ (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ))
        (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) ker_snd_le_comap_inl_comp_snd) 0 = ⊤ ∧
      Submodule.map (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).mkQ
        (eigenspace (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ) 0) ≠
        eigenspace ((LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)).mapQ
          (LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) (LinearMap.inl ℚ ℚ ℚ ∘ₗ LinearMap.snd ℚ ℚ ℚ)
          ker_snd_le_comap_inl_comp_snd) 0 := by
  have hnt : Nontrivial ((ℚ × ℚ) ⧸ LinearMap.ker (LinearMap.snd ℚ ℚ ℚ)) :=
    ⟨⟨0, Submodule.Quotient.mk ((0 : ℚ), (1 : ℚ)), fun h ↦ one_ne_zero <|
      LinearMap.mem_ker.mp ((Submodule.Quotient.mk_eq_zero _).mp h.symm)⟩⟩
  exact ⟨hnt, map_mkQ_maxGenEigenspace_inl_comp_snd, map_mkQ_eigenspace_inl_comp_snd,
    eigenspace_mapQ_inl_comp_snd, by
      rw [map_mkQ_eigenspace_inl_comp_snd, eigenspace_mapQ_inl_comp_snd]; exact bot_ne_top⟩

end JordanSharpness

end InvariantQuotient

end Module.End

end
