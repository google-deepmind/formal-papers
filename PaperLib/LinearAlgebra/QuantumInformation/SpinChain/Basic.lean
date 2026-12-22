module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.ZMod.Defs

/-!
# Quantum Spin-Chain Hilbert Spaces, Local Operator Embeddings, and Support Algebra

This module develops finite-dimensional quantum spin-chain Hilbert spaces
`SpinChainSpace N d := EuclideanSpace ℂ (Fin N → Fin d)` of $N$ sites with $d$-state local
degrees of freedom, bounded linear operator algebras `SpinChainOp N d`, canonical embeddings of
subset-supported (`embedSubsetOp`) and single-site (`embedSiteOp`) operators, the support
predicate `IsSupportedOn`, and the discrete Weyl–Heisenberg unitary family `weylUnitary`.

## Main definitions

- `PaperLib.QuantumInformation.LocalSpace`, `PaperLib.QuantumInformation.LocalOp`,
  `PaperLib.QuantumInformation.SpinChainSpace`, `PaperLib.QuantumInformation.SpinChainOp`:
  single-site and $N$-site qudit Hilbert spaces and operator algebras.
- `PaperLib.QuantumInformation.chainKet`, `PaperLib.QuantumInformation.spliceCfg`,
  `PaperLib.QuantumInformation.embedSubsetOp`, `PaperLib.QuantumInformation.embedSiteOp`,
  `PaperLib.QuantumInformation.IsSupportedOn`: computational basis kets, subset and sitewise
  operator embeddings, and the support predicate.
- `PaperLib.QuantumInformation.weylUnitary`: unitary Weyl–Heisenberg shift-and-phase operators on
  any site subset `ω : Finset (Fin N)` for `[NeZero d]`.

## Main results

- `PaperLib.QuantumInformation.ext_chainKet`, `PaperLib.QuantumInformation.matrixElem_mul`,
  `PaperLib.QuantumInformation.matrixElem_adjoint`: matrix-element calculus in the computational
  basis.
- `PaperLib.QuantumInformation.norm_embedSubsetOp`,
  `PaperLib.QuantumInformation.norm_embedSiteOp`,
  `PaperLib.QuantumInformation.IsSupportedOn.commute_of_disjoint`,
  `PaperLib.QuantumInformation.IsSupportedOn.lie_eq_zero_of_disjoint`: isometricity of local
  embeddings and disjoint-support commutation.
- `PaperLib.QuantumInformation.exists_noncommuting_site_ops_spinChain`: concrete non-commutativity
  witness on a 3-site qubit chain `SpinChainSpace 3 2`.

## References

- E. H. Lieb and D. W. Robinson, *The finite group velocity of quantum spin systems*,
  Comm. Math. Phys. **28** (1972), 251–257. DOI: `10.1007/bf01645779`.
- B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*,
  Comm. Math. Phys. **265** (2006), 119–130. DOI: `10.1007/s00220-006-1556-1`.
* Christopher L. Baldwin, *Sub-ballistic operator growth in spin chains with heavy-tailed random
  fields*, arXiv:2409.17242 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators InnerProductSpace

namespace PaperLib.QuantumInformation

section SpinChainSpace

/-- The $d$-dimensional local Hilbert space $\ell^2(\mathrm{Fin}\,d, \mathbb{C})$ at a single
site of a spin chain. -/
abbrev LocalSpace (d : ℕ) : Type :=
  EuclideanSpace ℂ (Fin d)

/-- Bounded $\mathbb{C}$-linear operators on the single-site Hilbert space `LocalSpace d`. -/
abbrev LocalOp (d : ℕ) : Type :=
  LocalSpace d →L[ℂ] LocalSpace d

/-- The $N$-site $d$-state quantum spin-chain Hilbert space
$\ell^2(\mathrm{Fin}\,N \to \mathrm{Fin}\,d, \mathbb{C})$. -/
abbrev SpinChainSpace (N d : ℕ) : Type :=
  EuclideanSpace ℂ (Fin N → Fin d)

/-- Bounded $\mathbb{C}$-linear operators on the $N$-site spin-chain Hilbert space. -/
abbrev SpinChainOp (N d : ℕ) : Type :=
  SpinChainSpace N d →L[ℂ] SpinChainSpace N d

/-- Promotes a $\mathbb{C}$-linear map between finite-dimensional complex inner product spaces to
a continuous linear operator `E →L[ℂ] F`. -/
@[expose] noncomputable def mkBoundedOp {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (toFun : E → F) (map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul' : ∀ (c : ℂ) x, toFun (c • x) = c • toFun x) : E →L[ℂ] F :=
  let L : E →ₗ[ℂ] F := { toFun := toFun, map_add' := map_add', map_smul' := map_smul' }
  { L with cont := L.continuous_of_finiteDimensional }

@[simp, grind =]
lemma mkBoundedOp_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (toFun : E → F) (map_add' : ∀ x y, toFun (x + y) = toFun x + toFun y)
    (map_smul' : ∀ (c : ℂ) x, toFun (c • x) = c • toFun x) (x : E) :
    mkBoundedOp toFun map_add' map_smul' x = toFun x :=
  rfl

private lemma sum_ofLp_smul_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v : EuclideanSpace ℂ ι) :
    ∑ i : ι, v.ofLp i • EuclideanSpace.single i (1 : ℂ) = v := by
  ext j
  simp [Pi.single_apply]

/-- Computational basis ket $|x\rangle \in \mathrm{SpinChainSpace}\,N\,d$ indexed by a site
configuration $x : \mathrm{Fin}\,N \to \mathrm{Fin}\,d$. -/
@[expose] noncomputable def chainKet {N d : ℕ} (x : Fin N → Fin d) : SpinChainSpace N d :=
  EuclideanSpace.single x 1

/-- Definitional expansion of `chainKet`. -/
lemma chainKet_def {N d : ℕ} (x : Fin N → Fin d) :
    chainKet x = EuclideanSpace.single x 1 :=
  rfl

/-- Coordinate evaluation of `chainKet x` at configuration $y$. -/
@[simp, grind =]
lemma chainKet_apply {N d : ℕ} (x y : Fin N → Fin d) :
    (chainKet x).ofLp y = if y = x then 1 else 0 := by
  simp [chainKet_def]

/-- Inner product with `chainKet x` on the left extracts the $x$-coordinate of $\psi$. -/
@[simp, grind =]
lemma inner_chainKet_left {N d : ℕ} (x : Fin N → Fin d) (ψ : SpinChainSpace N d) :
    ⟪chainKet x, ψ⟫_ℂ = ψ.ofLp x := by
  rw [chainKet_def, EuclideanSpace.inner_single_left, map_one, one_mul]

/-- Inner product with `chainKet x` on the right extracts the conjugate $x$-coordinate of $\psi$. -/
@[simp, grind =]
lemma inner_chainKet_right {N d : ℕ} (ψ : SpinChainSpace N d) (x : Fin N → Fin d) :
    ⟪ψ, chainKet x⟫_ℂ = starRingEnd ℂ (ψ.ofLp x) := by
  rw [chainKet_def, EuclideanSpace.inner_single_right, one_mul]

/-- Orthonormality of computational basis kets on `SpinChainSpace N d`. -/
lemma inner_chainKet_chainKet {N d : ℕ} (x y : Fin N → Fin d) :
    ⟪chainKet x, chainKet y⟫_ℂ = if x = y then 1 else 0 := by
  rw [inner_chainKet_left, chainKet_apply, eq_comm]

/-- Expansion of any vector $\psi \in \mathrm{SpinChainSpace}\,N\,d$ in the computational basis. -/
lemma sum_ofLp_smul_chainKet {N d : ℕ} (ψ : SpinChainSpace N d) :
    ∑ x : Fin N → Fin d, ψ.ofLp x • chainKet x = ψ :=
  sum_ofLp_smul_single ψ

/-- Matrix-element extensionality on `SpinChainOp N d`: two operators with identical computational
basis matrix elements $\langle x | A | y \rangle = \langle x | B | y \rangle$ are equal. -/
theorem ext_chainKet {N d : ℕ} {A B : SpinChainOp N d}
    (h : ∀ x y : Fin N → Fin d, ⟪chainKet x, A (chainKet y)⟫_ℂ = ⟪chainKet x, B (chainKet y)⟫_ℂ) :
    A = B := by
  ext ψ x
  rw [← inner_chainKet_left x (A ψ), ← inner_chainKet_left x (B ψ), ← sum_ofLp_smul_chainKet ψ,
    map_sum, map_sum, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, map_smul, inner_smul_right, inner_smul_right, h x y]

/-- Matrix element of an operator product $(A * B)$ in the computational basis. -/
lemma matrixElem_mul {N d : ℕ} (A B : SpinChainOp N d) (x y : Fin N → Fin d) :
    ⟪chainKet x, (A * B) (chainKet y)⟫_ℂ =
      ∑ z : Fin N → Fin d, ⟪chainKet x, A (chainKet z)⟫_ℂ * ⟪chainKet z, B (chainKet y)⟫_ℂ := by
  change ⟪chainKet x, A (B (chainKet y))⟫_ℂ = _
  conv_lhs => rw [← sum_ofLp_smul_chainKet (B (chainKet y)), map_sum, inner_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [map_smul, inner_smul_right, inner_chainKet_left z (B (chainKet y)), mul_comm]

/-- Matrix element of the adjoint operator $A^\dagger$ in the computational basis. -/
lemma matrixElem_adjoint {N d : ℕ} (A : SpinChainOp N d) (x y : Fin N → Fin d) :
    ⟪chainKet x, A.adjoint (chainKet y)⟫_ℂ =
      starRingEnd ℂ ⟪chainKet y, A (chainKet x)⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_right, inner_conj_symm]

end SpinChainSpace

section EmbeddingsAndSupport

/-- Splices two configurations $u, w : \mathrm{Fin}\,N \to \mathrm{Fin}\,d$ along a site subset
$S \subseteq \mathrm{Fin}\,N$, taking values from $u$ on $S$ and from $w$ on $S^c$. -/
@[expose] def spliceCfg {N d : ℕ} (S : Finset (Fin N)) (u w : Fin N → Fin d) : Fin N → Fin d :=
  fun i ↦ if i ∈ S then u i else w i

/-- Evaluation of `spliceCfg` at site $i$. -/
@[simp, grind =]
lemma spliceCfg_apply {N d : ℕ} (S : Finset (Fin N)) (u w : Fin N → Fin d) (i : Fin N) :
    spliceCfg S u w i = if i ∈ S then u i else w i :=
  rfl

/-- Splicing $u$ and $w$ along $S$ agrees with $u$ on $S$. -/
lemma spliceCfg_of_mem {N d : ℕ} {S : Finset (Fin N)} (u w : Fin N → Fin d) {i : Fin N}
    (hi : i ∈ S) : spliceCfg S u w i = u i :=
  ite_eq_left hi

/-- Splicing $u$ and $w$ along $S$ agrees with $w$ outside $S$. -/
lemma spliceCfg_of_notMem {N d : ℕ} {S : Finset (Fin N)} (u w : Fin N → Fin d) {i : Fin N}
    (hi : i ∉ S) : spliceCfg S u w i = w i :=
  ite_eq_right hi

/-- Splicing a configuration $x$ with itself along any subset $S$ recovers $x$. -/
@[simp]
lemma spliceCfg_self {N d : ℕ} (S : Finset (Fin N)) (x : Fin N → Fin d) :
    spliceCfg S x x = x := by
  ext i
  simp [ite_self]

/-- Splicing along $S$ and then along $S$ again keeps the inner $S$-component and outer
$S^c$-component. -/
@[simp]
lemma spliceCfg_spliceCfg_right {N d : ℕ} (S : Finset (Fin N)) (u v w : Fin N → Fin d) :
    spliceCfg S u (spliceCfg S v w) = spliceCfg S u w := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Splicing along $S$ on the left with `spliceCfg S u v` keeps $u$ on $S$. -/
@[simp]
lemma spliceCfg_spliceCfg_left {N d : ℕ} (S : Finset (Fin N)) (u v w : Fin N → Fin d) :
    spliceCfg S (spliceCfg S u v) w = spliceCfg S u w := by
  ext i
  by_cases hi : i ∈ S <;> simp [hi]

/-- Equivalence splitting `Fin N → Fin d` into coordinates on `S` and coordinates on `Sᶜ`. -/
private def splitCfgEquiv {N d : ℕ} (S : Finset (Fin N)) :
    (Fin N → Fin d) ≃ (S → Fin d) × ({i : Fin N // i ∉ S} → Fin d) where
  toFun x := (fun i ↦ x i.val, fun i ↦ x i.val)
  invFun p i := if h : i ∈ S then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
  left_inv x := by
    ext i
    by_cases hi : i ∈ S <;> simp [hi]
  right_inv p := by
    ext ⟨i, hi⟩ <;> simp [hi]

/-- Embeds a local operator $K$ acting on the subsystem Hilbert space
$\ell^2(S \to \mathrm{Fin}\,d, \mathbb{C})$ as $K_S \otimes I_{S^c}$ on `SpinChainSpace N d`. -/
noncomputable def embedSubsetOp {N d : ℕ} (S : Finset (Fin N))
    (K : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d)) :
    SpinChainOp N d :=
  mkBoundedOp
    (fun ψ ↦ WithLp.toLp 2 fun x ↦
      ∑ y : S → Fin d,
        ⟪EuclideanSpace.single (fun i : S ↦ x i.val) (1 : ℂ),
          K (EuclideanSpace.single y (1 : ℂ))⟫_ℂ *
          ψ.ofLp (fun i ↦ if h : i ∈ S then y ⟨i, h⟩ else x i))
    (fun ψ φ ↦ by
      ext x
      simp [mul_add, Finset.sum_add_distrib])
    (fun c ψ ↦ by
      ext x
      simp [Finset.mul_sum, mul_left_comm])

/-- Matrix element of `embedSubsetOp S K` between computational basis kets $|x\rangle$ and
$|z\rangle$. -/
@[grind =]
lemma matrixElem_embedSubsetOp {N d : ℕ} (S : Finset (Fin N))
    (K : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d))
    (x z : Fin N → Fin d) :
    ⟪chainKet x, embedSubsetOp S K (chainKet z)⟫_ℂ =
      if ∀ i ∉ S, x i = z i then
        ⟪EuclideanSpace.single (fun i : S ↦ x i.val) (1 : ℂ),
          K (EuclideanSpace.single (fun i : S ↦ z i.val) (1 : ℂ))⟫_ℂ
      else 0 := by
  classical
  rw [inner_chainKet_left]
  simp only [embedSubsetOp, mkBoundedOp_apply, chainKet_apply, mul_ite, mul_one, mul_zero]
  by_cases hout : ∀ i ∉ S, x i = z i
  · rw [ite_eq_left hout, Finset.sum_eq_single (fun i : S ↦ z i.val)]
    · have heq : (fun i : Fin N ↦ if h : i ∈ S then (fun k : S ↦ z k.val) ⟨i, h⟩ else x i) = z := by
        funext i
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi, hout i hi]
      rw [ite_eq_left heq]
    · intro y _ hy
      have hne : (fun i : Fin N ↦ if h : i ∈ S then y ⟨i, h⟩ else x i) ≠ z := by
        intro heq
        apply hy
        funext ⟨i, hi⟩
        have h1 := congr_fun heq i
        simpa [hi] using h1
      rw [ite_eq_right hne]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right hout]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    have hne : (fun i : Fin N ↦ if h : i ∈ S then y ⟨i, h⟩ else x i) ≠ z := by
      intro heq
      apply hout
      intro i hi
      have h1 := congr_fun heq i
      simpa [hi] using h1
    rw [ite_eq_right hne]

private lemma inner_single_one_single_one {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    ⟪EuclideanSpace.single a (1 : ℂ), EuclideanSpace.single b (1 : ℂ)⟫_ℂ =
      if a = b then 1 else 0 := by
  simp [EuclideanSpace.inner_single_left]

private lemma sum_single_inner_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K₁ K₂ : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) (a b : ι) :
    ∑ y : ι,
      ⟪EuclideanSpace.single a (1 : ℂ), K₁ (EuclideanSpace.single y (1 : ℂ))⟫_ℂ *
        ⟪EuclideanSpace.single y (1 : ℂ), K₂ (EuclideanSpace.single b (1 : ℂ))⟫_ℂ =
      ⟪EuclideanSpace.single a (1 : ℂ), (K₁ * K₂) (EuclideanSpace.single b (1 : ℂ))⟫_ℂ := by
  change _ = ⟪EuclideanSpace.single a (1 : ℂ), K₁ (K₂ (EuclideanSpace.single b (1 : ℂ)))⟫_ℂ
  conv_rhs => rw [← sum_ofLp_smul_single (K₂ (EuclideanSpace.single b (1 : ℂ))), map_sum, inner_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [map_smul, inner_smul_right,
    EuclideanSpace.inner_single_left y (1 : ℂ) (K₂ (EuclideanSpace.single b (1 : ℂ))),
    map_one, one_mul, mul_comm]

/-- Embedding the identity operator on $S$ yields the identity operator on the full chain. -/
@[simp]
lemma embedSubsetOp_one {N d : ℕ} (S : Finset (Fin N)) :
    embedSubsetOp S (1 : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d)) = 1 := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_embedSubsetOp]
  simp only [one_apply_eq_self, inner_chainKet_chainKet, inner_single_one_single_one]
  by_cases hout : ∀ i ∉ S, x i = z i
  · rw [ite_eq_left hout]
    by_cases hS : (fun i : S ↦ x i.val) = (fun i : S ↦ z i.val)
    · have hxz : x = z := funext fun i ↦
        if hi : i ∈ S then congr_fun hS ⟨i, hi⟩ else hout i hi
      simp [hxz]
    · have hxz : x ≠ z := fun h ↦ hS (funext fun ⟨i, _⟩ ↦ congr_fun h i)
      simp [hS, hxz]
  · rw [ite_eq_right hout]
    have hxz : x ≠ z := fun h ↦ hout fun i _ ↦ congr_fun h i
    simp [hxz]

/-- Embedding preserves operator addition. -/
@[simp]
lemma embedSubsetOp_add {N d : ℕ} (S : Finset (Fin N))
    (K₁ K₂ : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d)) :
    embedSubsetOp S (K₁ + K₂) = embedSubsetOp S K₁ + embedSubsetOp S K₂ := by
  apply ext_chainKet
  intro x z
  rw [add_apply, inner_add_right, matrixElem_embedSubsetOp, matrixElem_embedSubsetOp,
    matrixElem_embedSubsetOp]
  split_ifs
  · simp [inner_add_right]
  · simp

/-- Embedding preserves complex scalar multiplication. -/
@[simp]
lemma embedSubsetOp_smul {N d : ℕ} (S : Finset (Fin N)) (c : ℂ)
    (K : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d)) :
    embedSubsetOp S (c • K) = c • embedSubsetOp S K := by
  apply ext_chainKet
  intro x z
  rw [smul_apply, inner_smul_right, matrixElem_embedSubsetOp, matrixElem_embedSubsetOp]
  split_ifs
  · simp [inner_smul_right]
  · simp

/-- Embedding preserves operator multiplication. -/
@[simp]
lemma embedSubsetOp_mul {N d : ℕ} (S : Finset (Fin N))
    (K₁ K₂ : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d)) :
    embedSubsetOp S (K₁ * K₂) = embedSubsetOp S K₁ * embedSubsetOp S K₂ := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_mul, matrixElem_embedSubsetOp]
  rw [Fintype.sum_equiv (splitCfgEquiv S) _
    (fun p : (S → Fin d) × ({i : Fin N // i ∉ S} → Fin d) ↦
      ⟪chainKet x, embedSubsetOp S K₁ (chainKet ((splitCfgEquiv S).symm p))⟫_ℂ *
        ⟪chainKet ((splitCfgEquiv S).symm p), embedSubsetOp S K₂ (chainKet z)⟫_ℂ)
    (fun w ↦ by simp)]
  rw [Fintype.sum_prod_type]
  by_cases hout : ∀ i ∉ S, x i = z i
  · rw [ite_eq_left hout,
    ← sum_single_inner_single K₁ K₂ (fun i : S ↦ x i.val) (fun i : S ↦ z i.val)]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Finset.sum_eq_single (fun i : {i : Fin N // i ∉ S} ↦ x i.val)]
    · rw [matrixElem_embedSubsetOp, matrixElem_embedSubsetOp]
      have h1 : ∀ i ∉ S, x i = (splitCfgEquiv S).symm (y, fun i ↦ x i.val) i := fun i hi ↦ by
        simp [splitCfgEquiv, hi]
      have h2 : ∀ i ∉ S, (splitCfgEquiv S).symm (y, fun i ↦ x i.val) i = z i := fun i hi ↦ by
        simp [splitCfgEquiv, hi, hout i hi]
      rw [ite_eq_left h1, ite_eq_left h2]
      simp [splitCfgEquiv]
    · intro u _ hu
      rw [matrixElem_embedSubsetOp]
      have hne : ¬ (∀ i ∉ S, x i = (splitCfgEquiv S).symm (y, u) i) := by
        intro hall
        apply hu
        funext ⟨i, hi⟩
        simpa [splitCfgEquiv, hi] using (hall i hi).symm
      rw [ite_eq_right hne, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right hout]
    have hterm : ∀ (y : S → Fin d) (u : {i : Fin N // i ∉ S} → Fin d),
        ⟪chainKet x, embedSubsetOp S K₁ (chainKet ((splitCfgEquiv S).symm (y, u)))⟫_ℂ *
          ⟪chainKet ((splitCfgEquiv S).symm (y, u)), embedSubsetOp S K₂ (chainKet z)⟫_ℂ = 0 := by
      intro y u
      rw [matrixElem_embedSubsetOp, matrixElem_embedSubsetOp]
      split_ifs with h1 h2
      · exact (hout fun i hi ↦ (h1 i hi).trans (h2 i hi)).elim
      · simp
      · simp
      · simp
    simp_rw [hterm, Finset.sum_const_zero]

/-- Embedding commutes with taking the Hilbert-space adjoint. -/
@[simp]
lemma embedSubsetOp_adjoint {N d : ℕ} (S : Finset (Fin N))
    (K : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d)) :
    embedSubsetOp S K.adjoint = (embedSubsetOp S K).adjoint := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_adjoint, matrixElem_embedSubsetOp, matrixElem_embedSubsetOp]
  by_cases hout : ∀ i ∉ S, x i = z i
  · have hout' : ∀ i ∉ S, z i = x i := fun i hi ↦ (hout i hi).symm
    rw [ite_eq_left hout, ite_eq_left hout', ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  · have hout' : ¬ (∀ i ∉ S, z i = x i) := fun h ↦ hout fun i hi ↦ (h i hi).symm
    rw [ite_eq_right hout, ite_eq_right hout', map_zero]

/-- Embedding `embedSubsetOp S K` is an operator-norm isometry when `d ≠ 0`. -/
@[simp]
lemma norm_embedSubsetOp {N d : ℕ} [NeZero d] (S : Finset (Fin N))
    (K : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d)) :
    ‖embedSubsetOp S K‖ = ‖K‖ := by
  have hle : ‖embedSubsetOp S K‖ ≤ ‖K‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg K) fun ψ ↦ ?_
    let slice : ({i : Fin N // i ∉ S} → Fin d) → EuclideanSpace ℂ (S → Fin d) :=
      fun u ↦ WithLp.toLp 2 (fun y ↦ ψ.ofLp ((splitCfgEquiv S).symm (y, u)))
    have happly : ∀ y u, (embedSubsetOp S K ψ).ofLp ((splitCfgEquiv S).symm (y, u)) =
        (K (slice u)).ofLp y := by
      intro y u
      simp only [embedSubsetOp, mkBoundedOp_apply]
      have harg : (fun i : S ↦ ((splitCfgEquiv S).symm (y, u)) i.val) = y := by
        funext ⟨i, hi⟩; simp [splitCfgEquiv, hi]
      have hcfg : ∀ y' : S → Fin d,
          (fun i : Fin N ↦ if h : i ∈ S then y' ⟨i, h⟩ else ((splitCfgEquiv S).symm (y, u)) i) =
            (splitCfgEquiv S).symm (y', u) := by
        intro y'; funext i; by_cases hi : i ∈ S <;> simp [splitCfgEquiv, hi]
      simp_rw [harg, hcfg]
      have hrhs : (K (slice u)).ofLp y =
          ⟪EuclideanSpace.single y (1 : ℂ), K (slice u)⟫_ℂ := by
        simp [EuclideanSpace.inner_single_left]
      rw [hrhs]
      conv_rhs => rw [← sum_ofLp_smul_single (slice u), map_sum, inner_sum]
      refine Finset.sum_congr rfl fun y' _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm]
    have hnorm_sq : ‖embedSubsetOp S K ψ‖ ^ 2 ≤ (‖K‖ * ‖ψ‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        Fintype.sum_equiv (splitCfgEquiv S) _
          (fun p : (S → Fin d) × ({i : Fin N // i ∉ S} → Fin d) ↦
            ‖(embedSubsetOp S K ψ).ofLp ((splitCfgEquiv S).symm p)‖ ^ 2)
          (fun x ↦ by simp),
        Fintype.sum_prod_type]
      simp_rw [happly]
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [← EuclideanSpace.norm_sq_eq]
      calc ∑ u : {i : Fin N // i ∉ S} → Fin d, ‖K (slice u)‖ ^ 2
          ≤ ∑ u : {i : Fin N // i ∉ S} → Fin d, (‖K‖ * ‖slice u‖) ^ 2 := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            gcongr
            exact K.le_opNorm (slice u)
        _ = ‖K‖ ^ 2 * ∑ u : {i : Fin N // i ∉ S} → Fin d, ‖slice u‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ = (‖K‖ * ‖ψ‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq]
            congr 1
            rw [Fintype.sum_equiv (splitCfgEquiv S) (fun x ↦ ‖ψ.ofLp x‖ ^ 2)
              (fun p ↦ ‖ψ.ofLp ((splitCfgEquiv S).symm p)‖ ^ 2)
              (fun x ↦ by simp), Fintype.sum_prod_type, Finset.sum_comm]
            simp only [EuclideanSpace.norm_sq_eq, slice]
    exact (abs_le_of_sq_le_sq' hnorm_sq (mul_nonneg (norm_nonneg K) (norm_nonneg ψ))).2
  have hge : ‖K‖ ≤ ‖embedSubsetOp S K‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
    let u₀ : {i : Fin N // i ∉ S} → Fin d := fun _ ↦ 0
    let lift : SpinChainSpace N d := WithLp.toLp 2 fun x ↦
      if (fun i : {i : Fin N // i ∉ S} ↦ x i.val) = u₀ then
        φ.ofLp (fun i : S ↦ x i.val)
      else 0
    have hlift_norm : ‖lift‖ = ‖φ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_equiv (splitCfgEquiv S) _
          (fun p : (S → Fin d) × ({i : Fin N // i ∉ S} → Fin d) ↦
            ‖lift.ofLp ((splitCfgEquiv S).symm p)‖ ^ 2)
          (fun x ↦ by simp),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single u₀]
      · have h1 : (fun i : {i : Fin N // i ∉ S} ↦
            ((splitCfgEquiv S).symm (y, u₀)) i.val) = u₀ := by
          funext i; simp [splitCfgEquiv, i.property]
        have h2 : (fun i : S ↦ ((splitCfgEquiv S).symm (y, u₀)) i.val) = y := by
          funext i; simp [splitCfgEquiv, i.property]
        simp [lift, h1, h2]
      · intro u _ hu
        have h1 : (fun i : {i : Fin N // i ∉ S} ↦
            ((splitCfgEquiv S).symm (y, u)) i.val) ≠ u₀ := by
          intro heq
          apply hu
          funext i
          simpa [splitCfgEquiv, i.property] using congr_fun heq i
        simp [lift, h1]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have himg_norm : ‖K φ‖ ≤ ‖embedSubsetOp S K lift‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_equiv (splitCfgEquiv S) _
          (fun p : (S → Fin d) × ({i : Fin N // i ∉ S} → Fin d) ↦
            ‖(embedSubsetOp S K lift).ofLp ((splitCfgEquiv S).symm p)‖ ^ 2)
          (fun x ↦ by simp),
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun y _ ↦ ?_
      refine Finset.single_le_sum (fun u _ ↦ sq_nonneg _) (Finset.mem_univ u₀) |>.trans_eq' ?_
      have happly_u₀ : (embedSubsetOp S K lift).ofLp ((splitCfgEquiv S).symm (y, u₀)) =
          (K φ).ofLp y := by
        simp only [embedSubsetOp, mkBoundedOp_apply]
        have harg : (fun i : S ↦ ((splitCfgEquiv S).symm (y, u₀)) i.val) = y := by
          funext i; simp [splitCfgEquiv, i.property]
        have hlift_val : ∀ y' : S → Fin d,
            lift.ofLp (fun i : Fin N ↦ if h : i ∈ S then y' ⟨i, h⟩
              else ((splitCfgEquiv S).symm (y, u₀)) i) = φ.ofLp y' := by
          intro y'
          have h1 : (fun i : {i : Fin N // i ∉ S} ↦
              (if h : i.val ∈ S then y' ⟨i.val, h⟩
                else ((splitCfgEquiv S).symm (y, u₀)) i.val)) = u₀ := by
            funext i; simp [splitCfgEquiv, i.property]
          simp [lift, h1]
        simp_rw [harg, hlift_val]
        have hrhs : (K φ).ofLp y = ⟪EuclideanSpace.single y (1 : ℂ), K φ⟫_ℂ := by
          simp [EuclideanSpace.inner_single_left]
        rw [hrhs]
        conv_rhs => rw [← sum_ofLp_smul_single φ, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun y' _ ↦ ?_
        rw [map_smul, inner_smul_right, mul_comm]
      rw [happly_u₀]
    calc ‖K φ‖ ≤ ‖embedSubsetOp S K lift‖ := himg_norm
      _ ≤ ‖embedSubsetOp S K‖ * ‖lift‖ := (embedSubsetOp S K).le_opNorm lift
      _ = ‖embedSubsetOp S K‖ * ‖φ‖ := by rw [hlift_norm]
  exact le_antisymm hle hge

/-- Embeds a single-site operator $T : \mathrm{LocalOp}\,d$ acting on site $j \in \mathrm{Fin}\,N$
as $I \otimes \cdots \otimes T_j \otimes \cdots \otimes I$ on `SpinChainSpace N d`. -/
noncomputable def embedSiteOp {N d : ℕ} (j : Fin N) (T : LocalOp d) : SpinChainOp N d :=
  mkBoundedOp
    (fun ψ ↦ WithLp.toLp 2 fun x ↦
      ∑ b : Fin d,
        ⟪EuclideanSpace.single (x j) (1 : ℂ), T (EuclideanSpace.single b (1 : ℂ))⟫_ℂ *
          ψ.ofLp (Function.update x j b))
    (fun ψ φ ↦ by
      ext x
      simp [mul_add, Finset.sum_add_distrib])
    (fun c ψ ↦ by
      ext x
      simp [Finset.mul_sum, mul_left_comm])

/-- Matrix element of `embedSiteOp j T` between computational basis kets $|x\rangle$ and
$|z\rangle$. -/
@[grind =]
lemma matrixElem_embedSiteOp {N d : ℕ} (j : Fin N) (T : LocalOp d) (x z : Fin N → Fin d) :
    ⟪chainKet x, embedSiteOp j T (chainKet z)⟫_ℂ =
      if ∀ i ≠ j, x i = z i then
        ⟪EuclideanSpace.single (x j) (1 : ℂ), T (EuclideanSpace.single (z j) (1 : ℂ))⟫_ℂ
      else 0 := by
  classical
  rw [inner_chainKet_left]
  simp only [embedSiteOp, mkBoundedOp_apply, chainKet_apply, mul_ite, mul_one, mul_zero]
  by_cases hout : ∀ i ≠ j, x i = z i
  · rw [ite_eq_left hout, Finset.sum_eq_single (z j)]
    · have heq : Function.update x j (z j) = z := by
        funext i
        by_cases hi : i = j
        · subst hi; simp
        · simp [hi, hout i hi]
      rw [ite_eq_left heq]
    · intro b _ hb
      have hne : Function.update x j b ≠ z := fun heq ↦ hb (by simpa using congr_fun heq j)
      rw [ite_eq_right hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right hout]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hne : Function.update x j b ≠ z := by
      intro heq
      apply hout
      intro i hi
      simpa [hi] using congr_fun heq i
    rw [ite_eq_right hne]

/-- Embedding the identity operator at site $j$ yields the identity operator on the chain. -/
@[simp]
lemma embedSiteOp_one {N d : ℕ} (j : Fin N) :
    embedSiteOp j (1 : LocalOp d) = 1 := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_embedSiteOp]
  simp only [one_apply_eq_self, inner_chainKet_chainKet, inner_single_one_single_one]
  by_cases hout : ∀ i ≠ j, x i = z i
  · rw [ite_eq_left hout]
    by_cases hjj : x j = z j
    · have hxz : x = z := funext fun i ↦ if hi : i = j then hi ▸ hjj else hout i hi
      simp [hxz]
    · have hxz : x ≠ z := fun h ↦ hjj (congr_fun h j)
      simp [hjj, hxz]
  · rw [ite_eq_right hout]
    have hxz : x ≠ z := fun h ↦ hout fun i _ ↦ congr_fun h i
    simp [hxz]

/-- Single-site embedding preserves operator addition. -/
@[simp]
lemma embedSiteOp_add {N d : ℕ} (j : Fin N) (T₁ T₂ : LocalOp d) :
    embedSiteOp j (T₁ + T₂) = embedSiteOp j T₁ + embedSiteOp j T₂ := by
  apply ext_chainKet
  intro x z
  rw [add_apply, inner_add_right, matrixElem_embedSiteOp, matrixElem_embedSiteOp,
    matrixElem_embedSiteOp]
  split_ifs
  · simp [inner_add_right]
  · simp

/-- Single-site embedding preserves complex scalar multiplication. -/
@[simp]
lemma embedSiteOp_smul {N d : ℕ} (j : Fin N) (c : ℂ) (T : LocalOp d) :
    embedSiteOp j (c • T) = c • embedSiteOp j T := by
  apply ext_chainKet
  intro x z
  rw [smul_apply, inner_smul_right, matrixElem_embedSiteOp, matrixElem_embedSiteOp]
  split_ifs
  · simp [inner_smul_right]
  · simp

/-- Equivalence splitting `Fin N → Fin d` into coordinate `j` and remaining coordinates. -/
private def splitSiteEquiv {N d : ℕ} (j : Fin N) :
    (Fin N → Fin d) ≃ Fin d × ({i : Fin N // i ≠ j} → Fin d) where
  toFun x := (x j, fun i ↦ x i.val)
  invFun p i := if h : i = j then p.1 else p.2 ⟨i, h⟩
  left_inv x := by
    ext i
    by_cases hi : i = j <;> simp [hi]
  right_inv p := by
    ext
    · simp
    · rename_i i
      simp [i.property]

/-- Single-site embedding preserves operator multiplication at the same site $j$. -/
@[simp]
lemma embedSiteOp_mul {N d : ℕ} (j : Fin N) (T₁ T₂ : LocalOp d) :
    embedSiteOp j (T₁ * T₂) = embedSiteOp j T₁ * embedSiteOp j T₂ := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_mul, matrixElem_embedSiteOp]
  rw [Fintype.sum_equiv (splitSiteEquiv j) _
    (fun p : Fin d × ({i : Fin N // i ≠ j} → Fin d) ↦
      ⟪chainKet x, embedSiteOp j T₁ (chainKet ((splitSiteEquiv j).symm p))⟫_ℂ *
        ⟪chainKet ((splitSiteEquiv j).symm p), embedSiteOp j T₂ (chainKet z)⟫_ℂ)
    (fun w ↦ by simp)]
  rw [Fintype.sum_prod_type]
  by_cases hout : ∀ i ≠ j, x i = z i
  · rw [ite_eq_left hout, ← sum_single_inner_single T₁ T₂ (x j) (z j)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_eq_single (fun i : {i : Fin N // i ≠ j} ↦ x i.val)]
    · rw [matrixElem_embedSiteOp, matrixElem_embedSiteOp]
      have h1 : ∀ i ≠ j, x i = (splitSiteEquiv j).symm (b, fun i ↦ x i.val) i := fun i hi ↦ by
        simp [splitSiteEquiv, hi]
      have h2 : ∀ i ≠ j, (splitSiteEquiv j).symm (b, fun i ↦ x i.val) i = z i := fun i hi ↦ by
        simp [splitSiteEquiv, hi, hout i hi]
      rw [ite_eq_left h1, ite_eq_left h2]
      simp [splitSiteEquiv]
    · intro u _ hu
      rw [matrixElem_embedSiteOp]
      have hne : ¬ (∀ i ≠ j, x i = (splitSiteEquiv j).symm (b, u) i) := by
        intro hall
        apply hu
        funext i
        simpa [splitSiteEquiv, i.property] using (hall i.val i.property).symm
      rw [ite_eq_right hne, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  · rw [ite_eq_right hout]
    have hterm : ∀ (b : Fin d) (u : {i : Fin N // i ≠ j} → Fin d),
        ⟪chainKet x, embedSiteOp j T₁ (chainKet ((splitSiteEquiv j).symm (b, u)))⟫_ℂ *
          ⟪chainKet ((splitSiteEquiv j).symm (b, u)), embedSiteOp j T₂ (chainKet z)⟫_ℂ = 0 := by
      intro b u
      rw [matrixElem_embedSiteOp, matrixElem_embedSiteOp]
      split_ifs with h1 h2
      · exact (hout fun i hi ↦ (h1 i hi).trans (h2 i hi)).elim
      · simp
      · simp
      · simp
    simp_rw [hterm, Finset.sum_const_zero]

/-- Single-site embedding commutes with taking the Hilbert-space adjoint. -/
@[simp]
lemma embedSiteOp_adjoint {N d : ℕ} (j : Fin N) (T : LocalOp d) :
    embedSiteOp j T.adjoint = (embedSiteOp j T).adjoint := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_adjoint, matrixElem_embedSiteOp, matrixElem_embedSiteOp]
  by_cases hout : ∀ i ≠ j, x i = z i
  · have hout' : ∀ i ≠ j, z i = x i := fun i hi ↦ (hout i hi).symm
    rw [ite_eq_left hout, ite_eq_left hout', ContinuousLinearMap.adjoint_inner_right,
      inner_conj_symm]
  · have hout' : ¬ (∀ i ≠ j, z i = x i) := fun h ↦ hout fun i hi ↦ (h i hi).symm
    rw [ite_eq_right hout, ite_eq_right hout', map_zero]

/-- Single-site embedding `embedSiteOp j T` is an operator-norm isometry when `d ≠ 0`. -/
@[simp]
lemma norm_embedSiteOp {N d : ℕ} [NeZero d] (j : Fin N) (T : LocalOp d) :
    ‖embedSiteOp j T‖ = ‖T‖ := by
  have hle : ‖embedSiteOp j T‖ ≤ ‖T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun ψ ↦ ?_
    let slice : ({i : Fin N // i ≠ j} → Fin d) → LocalSpace d :=
      fun u ↦ WithLp.toLp 2 (fun b ↦ ψ.ofLp ((splitSiteEquiv j).symm (b, u)))
    have happly : ∀ b u, (embedSiteOp j T ψ).ofLp ((splitSiteEquiv j).symm (b, u)) =
        (T (slice u)).ofLp b := by
      intro b u
      simp only [embedSiteOp, mkBoundedOp_apply]
      have harg : ((splitSiteEquiv j).symm (b, u)) j = b := by simp [splitSiteEquiv]
      have hcfg : ∀ b' : Fin d,
          Function.update ((splitSiteEquiv j).symm (b, u)) j b' =
            (splitSiteEquiv j).symm (b', u) := by
        intro b'
        funext i
        by_cases hi : i = j
        · subst hi; simp [splitSiteEquiv]
        · simp [splitSiteEquiv, hi]
      simp_rw [harg, hcfg]
      have hrhs : (T (slice u)).ofLp b =
          ⟪EuclideanSpace.single b (1 : ℂ), T (slice u)⟫_ℂ := by
        simp [EuclideanSpace.inner_single_left]
      rw [hrhs]
      conv_rhs => rw [← sum_ofLp_smul_single (slice u), map_sum, inner_sum]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [map_smul, inner_smul_right, mul_comm]
    have hnorm_sq : ‖embedSiteOp j T ψ‖ ^ 2 ≤ (‖T‖ * ‖ψ‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq,
        Fintype.sum_equiv (splitSiteEquiv j) _
          (fun p : Fin d × ({i : Fin N // i ≠ j} → Fin d) ↦
            ‖(embedSiteOp j T ψ).ofLp ((splitSiteEquiv j).symm p)‖ ^ 2)
          (fun x ↦ by simp),
        Fintype.sum_prod_type]
      simp_rw [happly]
      conv_lhs => rw [Finset.sum_comm]
      simp_rw [← EuclideanSpace.norm_sq_eq]
      calc ∑ u : {i : Fin N // i ≠ j} → Fin d, ‖T (slice u)‖ ^ 2
          ≤ ∑ u : {i : Fin N // i ≠ j} → Fin d, (‖T‖ * ‖slice u‖) ^ 2 := by
            refine Finset.sum_le_sum fun u _ ↦ ?_
            gcongr
            exact T.le_opNorm (slice u)
        _ = ‖T‖ ^ 2 * ∑ u : {i : Fin N // i ≠ j} → Fin d, ‖slice u‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.mul_sum]
        _ = (‖T‖ * ‖ψ‖) ^ 2 := by
            rw [mul_pow, EuclideanSpace.norm_sq_eq]
            congr 1
            rw [Fintype.sum_equiv (splitSiteEquiv j) (fun x ↦ ‖ψ.ofLp x‖ ^ 2)
              (fun p ↦ ‖ψ.ofLp ((splitSiteEquiv j).symm p)‖ ^ 2)
              (fun x ↦ by simp), Fintype.sum_prod_type, Finset.sum_comm]
            simp only [EuclideanSpace.norm_sq_eq, slice]
    exact (abs_le_of_sq_le_sq' hnorm_sq (mul_nonneg (norm_nonneg T) (norm_nonneg ψ))).2
  have hge : ‖T‖ ≤ ‖embedSiteOp j T‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun φ ↦ ?_
    let u₀ : {i : Fin N // i ≠ j} → Fin d := fun _ ↦ 0
    let lift : SpinChainSpace N d := WithLp.toLp 2 fun x ↦
      if (fun i : {i : Fin N // i ≠ j} ↦ x i.val) = u₀ then φ.ofLp (x j) else 0
    have hlift_norm : ‖lift‖ = ‖φ‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_equiv (splitSiteEquiv j) _
          (fun p : Fin d × ({i : Fin N // i ≠ j} → Fin d) ↦
            ‖lift.ofLp ((splitSiteEquiv j).symm p)‖ ^ 2)
          (fun x ↦ by simp),
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_eq_single u₀]
      · have h1 : (fun i : {i : Fin N // i ≠ j} ↦
            ((splitSiteEquiv j).symm (b, u₀)) i.val) = u₀ := by
          funext i; simp [splitSiteEquiv, i.property]
        have h2 : ((splitSiteEquiv j).symm (b, u₀)) j = b := by simp [splitSiteEquiv]
        simp [lift, h1, h2]
      · intro u _ hu
        have h1 : (fun i : {i : Fin N // i ≠ j} ↦
            ((splitSiteEquiv j).symm (b, u)) i.val) ≠ u₀ := by
          intro heq
          apply hu
          funext i
          simpa [splitSiteEquiv, i.property] using congr_fun heq i
        simp [lift, h1]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    have himg_norm : ‖T φ‖ ≤ ‖embedSiteOp j T lift‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fintype.sum_equiv (splitSiteEquiv j) _
          (fun p : Fin d × ({i : Fin N // i ≠ j} → Fin d) ↦
            ‖(embedSiteOp j T lift).ofLp ((splitSiteEquiv j).symm p)‖ ^ 2)
          (fun x ↦ by simp),
        Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun b _ ↦ ?_
      refine Finset.single_le_sum (fun u _ ↦ sq_nonneg _) (Finset.mem_univ u₀) |>.trans_eq' ?_
      have happly_u₀ : (embedSiteOp j T lift).ofLp ((splitSiteEquiv j).symm (b, u₀)) =
          (T φ).ofLp b := by
        simp only [embedSiteOp, mkBoundedOp_apply]
        have harg : ((splitSiteEquiv j).symm (b, u₀)) j = b := by simp [splitSiteEquiv]
        have hlift_val : ∀ b' : Fin d,
            lift.ofLp (Function.update ((splitSiteEquiv j).symm (b, u₀)) j b') = φ.ofLp b' := by
          intro b'
          have h1 : (fun i : {i : Fin N // i ≠ j} ↦
              Function.update ((splitSiteEquiv j).symm (b, u₀)) j b' i.val) = u₀ := by
            funext i; simp [splitSiteEquiv, i.property]
          simp [lift, h1]
        simp_rw [harg, hlift_val]
        have hrhs : (T φ).ofLp b = ⟪EuclideanSpace.single b (1 : ℂ), T φ⟫_ℂ := by
          simp [EuclideanSpace.inner_single_left]
        rw [hrhs]
        conv_rhs => rw [← sum_ofLp_smul_single φ, map_sum, inner_sum]
        refine Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [map_smul, inner_smul_right, mul_comm]
      rw [happly_u₀]
    calc ‖T φ‖ ≤ ‖embedSiteOp j T lift‖ := himg_norm
      _ ≤ ‖embedSiteOp j T‖ * ‖lift‖ := (embedSiteOp j T).le_opNorm lift
      _ = ‖embedSiteOp j T‖ * ‖φ‖ := by rw [hlift_norm]
  exact le_antisymm hle hge

/-- Predicate expressing that an operator $A \in \mathrm{SpinChainOp}\,N\,d$ acts trivially outside
the site subset $S \subseteq \mathrm{Fin}\,N$, i.e., $A$ is of the form $K_S \otimes I_{S^c}$. -/
@[expose] def IsSupportedOn {N d : ℕ} (S : Finset (Fin N)) (A : SpinChainOp N d) : Prop :=
  (∀ x z : Fin N → Fin d, (¬ ∀ i ∉ S, x i = z i) →
    ⟪chainKet x, A (chainKet z)⟫_ℂ = 0) ∧
  (∀ x z x' z' : Fin N → Fin d,
    (∀ i ∈ S, x' i = x i) → (∀ i ∈ S, z' i = z i) →
    (∀ i ∉ S, x i = z i) → (∀ i ∉ S, x' i = z' i) →
    ⟪chainKet x', A (chainKet z')⟫_ℂ = ⟪chainKet x, A (chainKet z)⟫_ℂ)

/-- Matrix-element characterization of `IsSupportedOn`. -/
lemma isSupportedOn_iff {N d : ℕ} (S : Finset (Fin N)) (A : SpinChainOp N d) :
    IsSupportedOn S A ↔
      (∀ x z : Fin N → Fin d, (¬ ∀ i ∉ S, x i = z i) →
        ⟪chainKet x, A (chainKet z)⟫_ℂ = 0) ∧
      (∀ x z x' z' : Fin N → Fin d,
        (∀ i ∈ S, x' i = x i) → (∀ i ∈ S, z' i = z i) →
        (∀ i ∉ S, x i = z i) → (∀ i ∉ S, x' i = z' i) →
        ⟪chainKet x', A (chainKet z')⟫_ℂ = ⟪chainKet x, A (chainKet z)⟫_ℂ) :=
  Iff.rfl

/-- Every operator is supported on `Finset.univ`. -/
@[simp]
lemma isSupportedOn_univ {N d : ℕ} (A : SpinChainOp N d) :
    IsSupportedOn (Finset.univ : Finset (Fin N)) A := by
  refine ⟨fun x z h ↦ (h fun i hi ↦ (hi (Finset.mem_univ i)).elim).elim, ?_⟩
  intro x z x' z' hx hz _ _
  have hx' : x' = x := funext fun i ↦ hx i (Finset.mem_univ i)
  have hz' : z' = z := funext fun i ↦ hz i (Finset.mem_univ i)
  subst hx' hz'
  rfl

/-- The zero operator is supported on every site subset. -/
@[simp]
lemma isSupportedOn_zero {N d : ℕ} (S : Finset (Fin N)) :
    IsSupportedOn S (0 : SpinChainOp N d) := by
  refine ⟨fun x z _ ↦ by simp, fun x z x' z' _ _ _ _ ↦ by simp⟩

/-- The identity operator is supported on every site subset. -/
@[simp]
lemma isSupportedOn_one {N d : ℕ} (S : Finset (Fin N)) :
    IsSupportedOn S (1 : SpinChainOp N d) := by
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · simp only [one_apply_eq_self, inner_chainKet_chainKet]
    split_ifs with heq
    · exfalso; exact h fun i _ ↦ by rw [heq]
    · rfl
  · simp only [one_apply_eq_self, inner_chainKet_chainKet]
    by_cases h1 : x = z
    · have h2 : x' = z' := by
        funext i
        by_cases hi : i ∈ S
        · rw [hx i hi, hz i hi, h1]
        · exact hx'z' i hi
      simp [h1, h2]
    · have h2 : x' ≠ z' := by
        intro heq
        apply h1
        funext i
        by_cases hi : i ∈ S
        · rw [← hx i hi, ← hz i hi, heq]
        · exact hxz i hi
      simp [h1, h2]

/-- Every subset-embedded operator `embedSubsetOp S K` is supported on `S`. -/
@[simp]
lemma isSupportedOn_embedSubsetOp {N d : ℕ} (S : Finset (Fin N))
    (K : EuclideanSpace ℂ (S → Fin d) →L[ℂ] EuclideanSpace ℂ (S → Fin d)) :
    IsSupportedOn S (embedSubsetOp S K) := by
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · rw [matrixElem_embedSubsetOp, ite_eq_right]
    exact h
  · rw [matrixElem_embedSubsetOp, matrixElem_embedSubsetOp, ite_eq_left hx'z', ite_eq_left hxz]
    have hxS : (fun i : S ↦ x' i.val) = (fun i : S ↦ x i.val) := funext fun ⟨i, hi⟩ ↦ hx i hi
    have hzS : (fun i : S ↦ z' i.val) = (fun i : S ↦ z i.val) := funext fun ⟨i, hi⟩ ↦ hz i hi
    rw [hxS, hzS]

/-- Every single-site embedded operator `embedSiteOp j T` is supported on `{j}`. -/
@[simp]
lemma isSupportedOn_embedSiteOp {N d : ℕ} (j : Fin N) (T : LocalOp d) :
    IsSupportedOn ({j} : Finset (Fin N)) (embedSiteOp j T) := by
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · rw [matrixElem_embedSiteOp, ite_eq_right]
    intro hall
    exact h fun i hi ↦ hall i (Finset.mem_singleton.not.1 hi)
  · have hxz' : ∀ i ≠ j, x i = z i := fun i hi ↦ hxz i (Finset.mem_singleton.not.2 hi)
    have hx'z'' : ∀ i ≠ j, x' i = z' i := fun i hi ↦ hx'z' i (Finset.mem_singleton.not.2 hi)
    rw [matrixElem_embedSiteOp, matrixElem_embedSiteOp, ite_eq_left hx'z'', ite_eq_left hxz']
    rw [hx j (Finset.mem_singleton_self j), hz j (Finset.mem_singleton_self j)]

/-- Support is monotone under subset inclusion $S \subseteq T$. -/
lemma IsSupportedOn.mono {N d : ℕ} {S T : Finset (Fin N)} (hST : S ⊆ T)
    {A : SpinChainOp N d} (hA : IsSupportedOn S A) : IsSupportedOn T A := by
  refine ⟨fun x z h ↦ hA.1 x z fun hall ↦ h fun i hi ↦ hall i fun hiS ↦ hi (hST hiS), ?_⟩
  intro x z x' z' hx hz hxz hx'z'
  by_cases hS : ∀ i ∉ S, x i = z i
  · have hS' : ∀ i ∉ S, x' i = z' i := by
      intro i hiS
      by_cases hiT : i ∈ T
      · rw [hx i hiT, hz i hiT, hS i hiS]
      · exact hx'z' i hiT
    exact hA.2 x z x' z' (fun i hi ↦ hx i (hST hi)) (fun i hi ↦ hz i (hST hi)) hS hS'
  · have hS' : ¬ (∀ i ∉ S, x' i = z' i) := by
      intro hall
      apply hS
      intro i hiS
      by_cases hiT : i ∈ T
      · rw [← hx i hiT, ← hz i hiT, hall i hiS]
      · exact hxz i hiT
    rw [hA.1 x z hS, hA.1 x' z' hS']

/-- Operators supported on $S$ are closed under addition. -/
lemma IsSupportedOn.add {N d : ℕ} {S : Finset (Fin N)} {A B : SpinChainOp N d}
    (hA : IsSupportedOn S A) (hB : IsSupportedOn S B) : IsSupportedOn S (A + B) := by
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · simp [inner_add_right, hA.1 x z h, hB.1 x z h]
  · simp only [add_apply, inner_add_right]
    rw [hA.2 x z x' z' hx hz hxz hx'z', hB.2 x z x' z' hx hz hxz hx'z']

/-- Operators supported on $S$ are closed under negation. -/
lemma IsSupportedOn.neg {N d : ℕ} {S : Finset (Fin N)} {A : SpinChainOp N d}
    (hA : IsSupportedOn S A) : IsSupportedOn S (-A) := by
  refine ⟨fun x z h ↦ by simp [hA.1 x z h], fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  simp only [neg_apply, inner_neg_right, neg_inj]
  exact hA.2 x z x' z' hx hz hxz hx'z'

/-- Operators supported on $S$ are closed under subtraction. -/
lemma IsSupportedOn.sub {N d : ℕ} {S : Finset (Fin N)} {A B : SpinChainOp N d}
    (hA : IsSupportedOn S A) (hB : IsSupportedOn S B) : IsSupportedOn S (A - B) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

/-- Operators supported on $S$ are closed under $\mathbb{C}$-scalar multiplication. -/
lemma IsSupportedOn.smul {N d : ℕ} {S : Finset (Fin N)} (c : ℂ) {A : SpinChainOp N d}
    (hA : IsSupportedOn S A) : IsSupportedOn S (c • A) := by
  refine ⟨fun x z h ↦ by simp [inner_smul_right, hA.1 x z h],
    fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  simp only [smul_apply, inner_smul_right]
  rw [hA.2 x z x' z' hx hz hxz hx'z']

/-- Operators supported on $S$ are closed under finite sums. -/
lemma IsSupportedOn.finset_sum {N d : ℕ} {S : Finset (Fin N)} {ι : Type*} (s : Finset ι)
    (f : ι → SpinChainOp N d) (hf : ∀ i ∈ s, IsSupportedOn S (f i)) :
    IsSupportedOn S (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Operators supported on $S$ are closed under composition (operator multiplication). -/
lemma IsSupportedOn.mul {N d : ℕ} {S : Finset (Fin N)} {A B : SpinChainOp N d}
    (hA : IsSupportedOn S A) (hB : IsSupportedOn S B) : IsSupportedOn S (A * B) := by
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · rw [matrixElem_mul]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hw : ∀ i ∉ S, x i = w i
    · have hwz : ¬ (∀ i ∉ S, w i = z i) := fun h2 ↦ h fun i hi ↦ (hw i hi).trans (h2 i hi)
      rw [hB.1 w z hwz, mul_zero]
    · rw [hA.1 x w hw, zero_mul]
  · rw [matrixElem_mul, matrixElem_mul]
    have hbij : ∀ (u v : Fin N → Fin d),
        ∑ w : Fin N → Fin d, ⟪chainKet u, A (chainKet w)⟫_ℂ * ⟪chainKet w, B (chainKet v)⟫_ℂ =
          ∑ y : S → Fin d,
            ⟪chainKet u, A (chainKet (spliceCfg S (fun i ↦ if h : i ∈ S then y ⟨i, h⟩ else u i)
              u))⟫_ℂ *
            ⟪chainKet (spliceCfg S (fun i ↦ if h : i ∈ S then y ⟨i, h⟩ else u i) u),
              B (chainKet v)⟫_ℂ := by
      intro u v
      rw [Fintype.sum_equiv (splitCfgEquiv S) _
        (fun p : (S → Fin d) × ({i : Fin N // i ∉ S} → Fin d) ↦
          ⟪chainKet u, A (chainKet ((splitCfgEquiv S).symm p))⟫_ℂ *
            ⟪chainKet ((splitCfgEquiv S).symm p), B (chainKet v)⟫_ℂ)
        (fun w ↦ by simp)]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single (fun i : {i : Fin N // i ∉ S} ↦ u i.val)]
      · have hcfg_eq : (splitCfgEquiv S).symm (y, fun i : {i : Fin N // i ∉ S} ↦ u i.val) =
            spliceCfg S (fun i ↦ if h : i ∈ S then y ⟨i, h⟩ else u i) u := by
          funext i
          by_cases hi : i ∈ S <;> simp [splitCfgEquiv, hi]
        rw [hcfg_eq]
      · intro r _ hr
        have hne : ¬ (∀ i ∉ S, u i = (splitCfgEquiv S).symm (y, r) i) := by
          intro hall
          apply hr
          funext i
          simpa [splitCfgEquiv, i.property] using (hall i.val i.property).symm
        rw [hA.1 u _ hne, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hbij x z, hbij x' z']
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    set w := spliceCfg S (fun i ↦ if h : i ∈ S then y ⟨i, h⟩ else x i) x
    set w' := spliceCfg S (fun i ↦ if h : i ∈ S then y ⟨i, h⟩ else x' i) x'
    have hww' : ∀ i ∈ S, w' i = w i := fun i hi ↦ by simp [w, w', hi]
    have hxwz : ∀ i ∉ S, x i = w i := fun i hi ↦ by simp [w, hi]
    have hx'w'z' : ∀ i ∉ S, x' i = w' i := fun i hi ↦ by simp [w', hi]
    have hwz : ∀ i ∉ S, w i = z i := fun i hi ↦ by simp [w, hi, hxz i hi]
    have hw'z' : ∀ i ∉ S, w' i = z' i := fun i hi ↦ by simp [w', hi, hx'z' i hi]
    rw [hA.2 x w x' w' hx hww' hxwz hx'w'z', hB.2 w z w' z' hww' hz hwz hw'z']

/-- Operators supported on $S$ are closed under taking Hilbert-space adjoints. -/
lemma IsSupportedOn.adjoint {N d : ℕ} {S : Finset (Fin N)} {A : SpinChainOp N d}
    (hA : IsSupportedOn S A) : IsSupportedOn S A.adjoint := by
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · rw [matrixElem_adjoint, hA.1 z x fun h2 ↦ h fun i hi ↦ (h2 i hi).symm, map_zero]
  · simp only [matrixElem_adjoint]
    rw [hA.2 z x z' x' hz hx (fun i hi ↦ (hxz i hi).symm) (fun i hi ↦ (hx'z' i hi).symm)]

/-- Operators supported on $S$ are closed under the Lie bracket `⁅A, B⁆ = A * B - B * A`. -/
lemma IsSupportedOn.lie {N d : ℕ} {S : Finset (Fin N)} {A B : SpinChainOp N d}
    (hA : IsSupportedOn S A) (hB : IsSupportedOn S B) : IsSupportedOn S ⁅A, B⁆ :=
  (hA.mul hB).sub (hB.mul hA)

/-- The set of operators supported on $S$ is topologically closed in the operator norm. -/
lemma isClosed_isSupportedOn {N d : ℕ} (S : Finset (Fin N)) :
    IsClosed {A : SpinChainOp N d | IsSupportedOn S A} := by
  have heq : {A : SpinChainOp N d | IsSupportedOn S A} =
      (⋂ p : {p : (Fin N → Fin d) × (Fin N → Fin d) // ¬ ∀ i ∉ S, p.1 i = p.2 i},
        {A : SpinChainOp N d | ⟪chainKet p.val.1, A (chainKet p.val.2)⟫_ℂ = 0}) ∩
      (⋂ q : {q : ((Fin N → Fin d) × (Fin N → Fin d)) × ((Fin N → Fin d) × (Fin N → Fin d)) //
          (∀ i ∈ S, q.2.1 i = q.1.1 i) ∧ (∀ i ∈ S, q.2.2 i = q.1.2 i) ∧
          (∀ i ∉ S, q.1.1 i = q.1.2 i) ∧ (∀ i ∉ S, q.2.1 i = q.2.2 i)},
        {A : SpinChainOp N d |
          ⟪chainKet q.val.2.1, A (chainKet q.val.2.2)⟫_ℂ =
            ⟪chainKet q.val.1.1, A (chainKet q.val.1.2)⟫_ℂ}) := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Subtype.forall, Prod.forall,
      and_imp, isSupportedOn_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun p ↦ ?_) (isClosed_iInter fun q ↦ ?_)
  · exact isClosed_eq
      (continuous_const.inner ((ContinuousLinearMap.apply ℂ _ (chainKet p.val.2)).continuous))
      continuous_const
  · exact isClosed_eq
      (continuous_const.inner ((ContinuousLinearMap.apply ℂ _ (chainKet q.val.2.2)).continuous))
      (continuous_const.inner ((ContinuousLinearMap.apply ℂ _ (chainKet q.val.1.2)).continuous))

/-- Operators supported on disjoint subsets $S$ and $T$ commute: $A * B = B * A$. -/
theorem IsSupportedOn.commute_of_disjoint {N d : ℕ} {S T : Finset (Fin N)}
    (hST : Disjoint S T) {A B : SpinChainOp N d}
    (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) : A * B = B * A := by
  apply ext_chainKet
  intro x y
  rw [matrixElem_mul, matrixElem_mul]
  by_cases hout : ∀ i ∉ S ∪ T, x i = y i
  · set z₁ := spliceCfg S y x
    set z₂ := spliceCfg T y x
    rw [Finset.sum_eq_single z₁]
    · rw [Finset.sum_eq_single z₂]
      · have hz₁T : ∀ i ∉ T, z₁ i = y i := by
          intro i hiT
          by_cases hiS : i ∈ S
          · simp [z₁, hiS]
          · have hiST : i ∉ S ∪ T := Finset.mem_union.not.2 (not_or.2 ⟨hiS, hiT⟩)
            simp [z₁, hiS, hout i hiST]
        have hz₂S : ∀ i ∉ S, z₂ i = y i := by
          intro i hiS
          by_cases hiT : i ∈ T
          · simp [z₂, hiT]
          · have hiST : i ∉ S ∪ T := Finset.mem_union.not.2 (not_or.2 ⟨hiS, hiT⟩)
            simp [z₂, hiT, hout i hiST]
        have hAeq : ⟪chainKet z₂, A (chainKet y)⟫_ℂ = ⟪chainKet x, A (chainKet z₁)⟫_ℂ := by
          refine hA.2 x z₁ z₂ y ?_ ?_ ?_ hz₂S
          · intro i hiS
            have hiT : i ∉ T := Finset.disjoint_left.1 hST hiS
            simp [z₂, hiT]
          · intro i hiS
            simp [z₁, hiS]
          · intro i hiS
            simp [z₁, hiS]
        have hBeq : ⟪chainKet x, B (chainKet z₂)⟫_ℂ = ⟪chainKet z₁, B (chainKet y)⟫_ℂ := by
          refine hB.2 z₁ y x z₂ ?_ ?_ hz₁T ?_
          · intro i hiT
            have hiS : i ∉ S := Finset.disjoint_right.1 hST hiT
            simp [z₁, hiS]
          · intro i hiT
            simp [z₂, hiT]
          · intro i hiT
            simp [z₂, hiT]
        rw [← hAeq, ← hBeq, mul_comm]
      · intro w _ hw
        by_cases hwT : ∀ i ∉ T, x i = w i
        · have hwS : ¬ (∀ i ∉ S, w i = y i) := by
            intro hall
            apply hw
            ext i
            by_cases hiT : i ∈ T
            · have hiS : i ∉ S := Finset.disjoint_right.1 hST hiT
              simp [z₂, hiT, hall i hiS]
            · simp [z₂, hiT, (hwT i hiT).symm]
          rw [hA.1 w y hwS, mul_zero]
        · rw [hB.1 x w hwT, zero_mul]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · intro w _ hw
      by_cases hwS : ∀ i ∉ S, x i = w i
      · have hwT : ¬ (∀ i ∉ T, w i = y i) := by
          intro hall
          apply hw
          ext i
          by_cases hiS : i ∈ S
          · simp [z₁, hiS, hall i (Finset.disjoint_left.1 hST hiS)]
          · simp [z₁, hiS, (hwS i hiS).symm]
        rw [hB.1 w y hwT, mul_zero]
      · rw [hA.1 x w hwS, zero_mul]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · push Not at hout
    obtain ⟨i₀, hi₀, hxy⟩ := hout
    have hi₀S : i₀ ∉ S := fun h ↦ hi₀ (Finset.mem_union_left T h)
    have hi₀T : i₀ ∉ T := fun h ↦ hi₀ (Finset.mem_union_right S h)
    have hzero : ∀ (P Q : SpinChainOp N d) (R U : Finset (Fin N)),
        IsSupportedOn R P → IsSupportedOn U Q → i₀ ∉ R → i₀ ∉ U →
        ∑ w : Fin N → Fin d,
          ⟪chainKet x, P (chainKet w)⟫_ℂ * ⟪chainKet w, Q (chainKet y)⟫_ℂ = 0 := by
      intro P Q R U hP hQ hiR hiU
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      by_cases hxw : x i₀ = w i₀
      · have hwy : ¬ (∀ i ∉ U, w i = y i) := fun h ↦ hxy (hxw.trans (h i₀ hiU))
        rw [hQ.1 w y hwy, mul_zero]
      · have hxw' : ¬ (∀ i ∉ R, x i = w i) := fun h ↦ hxw (h i₀ hiR)
        rw [hP.1 x w hxw', zero_mul]
    rw [hzero A B S T hA hB hi₀S hi₀T, hzero B A T S hB hA hi₀T hi₀S]

/-- Operators supported on disjoint subsets $S$ and $T$ have vanishing commutator `⁅A, B⁆ = 0`. -/
theorem IsSupportedOn.lie_eq_zero_of_disjoint {N d : ℕ} {S T : Finset (Fin N)}
    (hST : Disjoint S T) {A B : SpinChainOp N d}
    (hA : IsSupportedOn S A) (hB : IsSupportedOn T B) : ⁅A, B⁆ = 0 := by
  change A * B - B * A = 0
  rw [hA.commute_of_disjoint hST hB, sub_self]

end EmbeddingsAndSupport

section WeylUnitary

/-- Coordinate shift map on configurations supported on $\omega \subseteq \mathrm{Fin}\,N$ for a
shift vector $u : \omega \to \mathrm{ZMod}\,d$ when `[NeZero d]`. -/
@[expose] noncomputable def weylShift {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u : ω → ZMod d)
    (x : Fin N → Fin d) : Fin N → Fin d :=
  fun i ↦ if h : i ∈ ω then ⟨((x i : ZMod d) + u ⟨i, h⟩).val, ZMod.val_lt _⟩ else x i

@[simp, grind =]
lemma weylShift_apply_of_mem {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u : ω → ZMod d)
    (x : Fin N → Fin d) {i : Fin N} (hi : i ∈ ω) :
    weylShift ω u x i = ⟨((x i : ZMod d) + u ⟨i, hi⟩).val, ZMod.val_lt _⟩ :=
  dite_eq_left hi

@[simp, grind =]
lemma weylShift_apply_of_notMem {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u : ω → ZMod d)
    (x : Fin N → Fin d) {i : Fin N} (hi : i ∉ ω) :
    weylShift ω u x i = x i :=
  dite_eq_right hi

@[simp]
lemma weylShift_neg_weylShift {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u : ω → ZMod d)
    (x : Fin N → Fin d) :
    weylShift ω (-u) (weylShift ω u x) = x := by
  funext i
  by_cases hi : i ∈ ω
  · apply Fin.ext
    simp [hi, ZMod.natCast_val, ZMod.cast_id', Nat.mod_eq_of_lt (x i).isLt]
  · simp [hi]

@[simp]
lemma weylShift_weylShift_neg {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u : ω → ZMod d)
    (x : Fin N → Fin d) :
    weylShift ω u (weylShift ω (-u) x) = x := by
  simpa using weylShift_neg_weylShift ω (-u) x

/-- Phase factor $\exp\bigl(\frac{2\pi i}{d} \sum_{i \in \omega} v_i x_i\bigr)$ for the discrete
Weyl–Heisenberg unitary on $\omega$. -/
@[expose] noncomputable def weylPhase {N d : ℕ} (ω : Finset (Fin N)) (v : ω → ZMod d)
    (x : Fin N → Fin d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    (((∑ i : ω, (v i).val * (x i.val).val : ℕ) : ℝ) / (d : ℝ)))

/-- Definitional expansion of `weylPhase`. -/
lemma weylPhase_def {N d : ℕ} (ω : Finset (Fin N)) (v : ω → ZMod d) (x : Fin N → Fin d) :
    weylPhase ω v x = Complex.exp (2 * Real.pi * Complex.I *
      (((∑ i : ω, (v i).val * (x i.val).val : ℕ) : ℝ) / (d : ℝ))) :=
  rfl

lemma norm_weylPhase {N d : ℕ} (ω : Finset (Fin N)) (v : ω → ZMod d) (x : Fin N → Fin d) :
    ‖weylPhase ω v x‖ = 1 := by
  rw [weylPhase]
  have h : (2 : ℂ) * Real.pi * Complex.I *
      (((∑ i : ω, (v i).val * (x i.val).val : ℕ) : ℝ) / (d : ℝ)) =
      ((2 * Real.pi * (((∑ i : ω, (v i).val * (x i.val).val : ℕ) : ℝ) / (d : ℝ)) : ℝ) : ℂ) *
        Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

lemma star_weylPhase {N d : ℕ} (ω : Finset (Fin N)) (v : ω → ZMod d) (x : Fin N → Fin d) :
    starRingEnd ℂ (weylPhase ω v x) =
      Complex.exp (- (2 * Real.pi * Complex.I *
        (((∑ i : ω, (v i).val * (x i.val).val : ℕ) : ℝ) / (d : ℝ)))) := by
  rw [weylPhase, ← Complex.exp_conj]
  congr 1
  simp [Complex.conj_ofReal, map_ofNat]

/-- Discrete Weyl–Heisenberg shift-and-phase unitary operator supported on $\omega \subseteq
\mathrm{Fin}\,N$, used to express partial trace over $\omega$ via unitary twirling. -/
noncomputable def weylUnitary {N d : ℕ} [NeZero d] (ω : Finset (Fin N))
    (u v : ω → ZMod d) : SpinChainOp N d :=
  mkBoundedOp
    (fun ψ ↦ WithLp.toLp 2 fun x ↦ weylPhase ω v x * ψ.ofLp (weylShift ω u x))
    (fun ψ φ ↦ by
      ext x
      simp [mul_add])
    (fun c ψ ↦ by
      ext x
      simp [mul_left_comm])

/-- Coordinate evaluation of `weylUnitary ω u v`. -/
@[simp, grind =]
lemma weylUnitary_apply {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u v : ω → ZMod d)
    (ψ : SpinChainSpace N d) (x : Fin N → Fin d) :
    (weylUnitary ω u v ψ).ofLp x = weylPhase ω v x * ψ.ofLp (weylShift ω u x) := by
  simp [weylUnitary]

/-- Computational-basis matrix element of `weylUnitary ω u v`. -/
@[grind =]
lemma matrixElem_weylUnitary {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u v : ω → ZMod d)
    (x z : Fin N → Fin d) :
    ⟪chainKet x, weylUnitary ω u v (chainKet z)⟫_ℂ =
      if weylShift ω u x = z then weylPhase ω v x else 0 := by
  rw [inner_chainKet_left, weylUnitary_apply, chainKet_apply]
  split_ifs <;> simp

/-- `weylUnitary ω u v` is an isometry on `SpinChainSpace N d`. -/
lemma norm_weylUnitary_apply {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u v : ω → ZMod d)
    (ψ : SpinChainSpace N d) :
    ‖weylUnitary ω u v ψ‖ = ‖ψ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  simp only [EuclideanSpace.norm_sq_eq, weylUnitary_apply, norm_mul, norm_weylPhase, one_mul]
  let e : (Fin N → Fin d) ≃ (Fin N → Fin d) :=
    { toFun := weylShift ω u
      invFun := weylShift ω (-u)
      left_inv := weylShift_neg_weylShift ω u
      right_inv := weylShift_weylShift_neg ω u }
  exact Fintype.sum_equiv e (fun x ↦ ‖ψ.ofLp (weylShift ω u x)‖ ^ 2)
    (fun z ↦ ‖ψ.ofLp z‖ ^ 2) (fun _ ↦ rfl)

/-- Operator norm bound `‖weylUnitary ω u v‖ ≤ 1`. -/
lemma norm_weylUnitary_le {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u v : ω → ZMod d) :
    ‖weylUnitary ω u v‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ by
    rw [norm_weylUnitary_apply, one_mul]

/-- Left unitarity: `(weylUnitary ω u v).adjoint * weylUnitary ω u v = 1`. -/
@[simp]
lemma weylUnitary_adjoint_mul_self {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u v : ω → ZMod d) :
    (weylUnitary ω u v).adjoint * weylUnitary ω u v = 1 := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_mul, one_apply_eq_self, inner_chainKet_chainKet]
  simp_rw [matrixElem_adjoint, matrixElem_weylUnitary]
  rw [Finset.sum_eq_single (weylShift ω (-u) x)]
  · simp only [weylShift_weylShift_neg, ↓reduceIte]
    by_cases h : x = z
    · subst h
      simp only [↓reduceIte, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_weylPhase]
      norm_num
    · simp only [h, ↓reduceIte, mul_zero]
  · intro w _ hw
    have hne : weylShift ω u w ≠ x := fun heq ↦ hw (by rw [← heq, weylShift_neg_weylShift])
    simp only [hne, ↓reduceIte, map_zero, zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- Right unitarity: `weylUnitary ω u v * (weylUnitary ω u v).adjoint = 1`. -/
@[simp]
lemma weylUnitary_mul_adjoint_self {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u v : ω → ZMod d) :
    weylUnitary ω u v * (weylUnitary ω u v).adjoint = 1 := by
  apply ext_chainKet
  intro x z
  rw [matrixElem_mul, one_apply_eq_self, inner_chainKet_chainKet]
  simp_rw [matrixElem_adjoint, matrixElem_weylUnitary]
  rw [Finset.sum_eq_single (weylShift ω u x)]
  · simp only [↓reduceIte]
    by_cases h : x = z
    · subst h
      simp only [↓reduceIte, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_weylPhase]
      norm_num
    · have hne : weylShift ω u z ≠ weylShift ω u x := fun heq ↦ h (by
        simpa using (congr_arg (weylShift ω (-u)) heq).symm)
      simp only [hne, h, ↓reduceIte, map_zero, mul_zero]
  · intro w _ hw
    simp only [Ne.symm hw, ↓reduceIte, zero_mul]
  · intro hmem
    exact (hmem (Finset.mem_univ _)).elim

/-- `weylUnitary ω u v` is supported on $\omega$. -/
@[simp]
lemma isSupportedOn_weylUnitary {N d : ℕ} [NeZero d] (ω : Finset (Fin N)) (u v : ω → ZMod d) :
    IsSupportedOn ω (weylUnitary ω u v) := by
  refine ⟨fun x z h ↦ ?_, fun x z x' z' hx hz hxz hx'z' ↦ ?_⟩
  · rw [matrixElem_weylUnitary, ite_eq_right]
    intro heq
    apply h
    intro i hi
    rw [← heq, weylShift_apply_of_notMem ω u x hi]
  · rw [matrixElem_weylUnitary, matrixElem_weylUnitary]
    have hphase : weylPhase ω v x' = weylPhase ω v x := by
      simp only [weylPhase]
      have hsum : (∑ i : ω, (v i).val * (x' i.val).val) = ∑ i : ω, (v i).val * (x i.val).val := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hx i.val i.property]
      rw [hsum]
    have hshift : weylShift ω u x' = z' ↔ weylShift ω u x = z := by
      constructor <;> intro heq <;> funext i
      · by_cases hi : i ∈ ω
        · apply Fin.ext
          simpa [hi, hx i hi, hz i hi] using congr_arg Fin.val (congr_fun heq i)
        · rw [weylShift_apply_of_notMem ω u x hi, ← hxz i hi]
      · by_cases hi : i ∈ ω
        · apply Fin.ext
          simpa [hi, hx i hi, hz i hi] using congr_arg Fin.val (congr_fun heq i)
        · rw [weylShift_apply_of_notMem ω u x' hi, ← hx'z' i hi]
    by_cases h1 : weylShift ω u x' = z'
    · have h2 : weylShift ω u x = z := hshift.1 h1
      simp [h1, h2, hphase]
    · have h2 : weylShift ω u x ≠ z := fun h ↦ h1 (hshift.2 h)
      simp [h1, h2]

/-- Concrete non-vacuity and non-commutativity witness on a 3-site qubit chain (`N = 3, d = 2`):
single-site Pauli-$X$ and Pauli-$Z$ embeddings at site `0` fail to commute, while single-site
embeddings at distinct sites `0` and `2` commute. -/
theorem exists_noncommuting_site_ops_spinChain :
    ∃ (X₀ Z₀ Z₂ : SpinChainOp 3 2),
      IsSupportedOn ({0} : Finset (Fin 3)) X₀ ∧
      IsSupportedOn ({0} : Finset (Fin 3)) Z₀ ∧
      IsSupportedOn ({2} : Finset (Fin 3)) Z₂ ∧
      ⁅X₀, Z₀⁆ ≠ 0 ∧
      ⁅X₀, Z₂⁆ = 0 := by
  let xLocal : LocalOp 2 :=
    mkBoundedOp
      (fun φ ↦ WithLp.toLp 2 (fun b : Fin 2 ↦ if b = 0 then φ.ofLp 1 else φ.ofLp 0))
      (fun φ ψ ↦ by ext b; fin_cases b <;> simp)
      (fun c φ ↦ by ext b; fin_cases b <;> simp)
  let zLocal : LocalOp 2 :=
    mkBoundedOp
      (fun φ ↦ WithLp.toLp 2 (fun b : Fin 2 ↦ if b = 0 then φ.ofLp 0 else -φ.ofLp 1))
      (fun φ ψ ↦ by ext b; fin_cases b <;> simp [add_comm])
      (fun c φ ↦ by ext b; fin_cases b <;> simp)
  refine ⟨embedSiteOp 0 xLocal, embedSiteOp 0 zLocal, embedSiteOp 2 zLocal,
    isSupportedOn_embedSiteOp 0 xLocal, isSupportedOn_embedSiteOp 0 zLocal,
    isSupportedOn_embedSiteOp 2 zLocal, ?_, ?_⟩
  · intro hcomm
    let cfg₀ : Fin 3 → Fin 2 := fun _ ↦ 0
    let cfg₁ : Fin 3 → Fin 2 := Function.update cfg₀ 0 1
    have hme := congr_arg (fun A : SpinChainOp 3 2 ↦ ⟪chainKet cfg₀, A (chainKet cfg₁)⟫_ℂ) hcomm
    have hx₀₁ : ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℂ),
        xLocal (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))⟫_ℂ = 1 := by
      rw [EuclideanSpace.inner_single_left]
      simp [xLocal]
    have hXZ : ⟪chainKet cfg₀,
        (embedSiteOp (N := 3) 0 xLocal * embedSiteOp (N := 3) 0 zLocal) (chainKet cfg₁)⟫_ℂ =
        -1 := by
      rw [← embedSiteOp_mul, matrixElem_embedSiteOp, ite_eq_left]
      · have hmul : (xLocal * zLocal) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
            - xLocal (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
          ext b
          fin_cases b <;> simp [xLocal, zLocal]
        change ⟪EuclideanSpace.single (cfg₀ 0) (1 : ℂ),
          (xLocal * zLocal) (EuclideanSpace.single (cfg₁ 0) (1 : ℂ))⟫_ℂ = -1
        have hc0 : cfg₀ 0 = 0 := rfl
        have hc1 : cfg₁ 0 = 1 := rfl
        rw [hc0, hc1, hmul, inner_neg_right, hx₀₁]
      · intro i hi
        simp [cfg₁, hi]
    have hZX : ⟪chainKet cfg₀,
        (embedSiteOp (N := 3) 0 zLocal * embedSiteOp (N := 3) 0 xLocal) (chainKet cfg₁)⟫_ℂ =
        1 := by
      rw [← embedSiteOp_mul, matrixElem_embedSiteOp, ite_eq_left]
      · have hmul : (zLocal * xLocal) (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) =
            EuclideanSpace.single (0 : Fin 2) (1 : ℂ) := by
          ext b
          fin_cases b <;> simp [xLocal, zLocal]
        change ⟪EuclideanSpace.single (cfg₀ 0) (1 : ℂ),
          (zLocal * xLocal) (EuclideanSpace.single (cfg₁ 0) (1 : ℂ))⟫_ℂ = 1
        have hc0 : cfg₀ 0 = 0 := rfl
        have hc1 : cfg₁ 0 = 1 := rfl
        rw [hc0, hc1, hmul, EuclideanSpace.inner_single_left]
        simp
      · intro i hi
        simp [cfg₁, hi]
    have hzero : (-1 : ℂ) - 1 = 0 := by
      have : ⟪chainKet cfg₀,
          (embedSiteOp (N := 3) 0 xLocal * embedSiteOp (N := 3) 0 zLocal -
            embedSiteOp (N := 3) 0 zLocal * embedSiteOp (N := 3) 0 xLocal)
            (chainKet cfg₁)⟫_ℂ = 0 := by
        simpa [Ring.lie_def] using hme
      rw [sub_apply, inner_sub_right, hXZ, hZX] at this
      exact this
    norm_num at hzero
  · exact IsSupportedOn.lie_eq_zero_of_disjoint (by simp)
      (isSupportedOn_embedSiteOp 0 xLocal) (isSupportedOn_embedSiteOp 2 zLocal)

end WeylUnitary

end PaperLib.QuantumInformation


