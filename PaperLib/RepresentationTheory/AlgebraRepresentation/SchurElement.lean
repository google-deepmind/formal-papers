module

public import PaperLib.RepresentationTheory.AlgebraRepresentation.RepresentationTrace
public import PaperLib.RepresentationTheory.AlgebraRepresentation.SymmetrizingTrace
public import PaperLib.RepresentationTheory.BrauerBlock.SchurSplit

import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import TauCeti.RingTheory.Semisimple.Schur
import TauCeti.RingTheory.Semisimple.Wedderburn.Blocks

/-!
# Central Character Elements, Geck–Pfeiffer Schur Elements, and Split Block Idempotents

Building on `SymmetrizingTrace`, `RepresentationTrace`, and `Algebra.IsSchurSplit`, this module
develops the characteristic-free representation theory of symmetric algebras $(A, \tau)$:

1. **Central character elements (`LinearMap.IsSymmetrizingTrace.centralCharElem`)**: for any left
   $A$-module $V$ over a commutative ring $R$, $z_V = \sum_i \tau_V(b_i) b_i^\vee$ satisfies
   $\tau(z_V x) = \tau_V(x)$, lies in `Subalgebra.center R A`, is independent of the choice of
   finite $R$-basis $b$ of $A$ and invariant under $A$-linear equivalence, and over a field $K$
   annihilates every simple left $A$-module $W \not\simeq_A V$.
2. **Geck–Pfeiffer Schur elements, Casimir operator formula, and projectivity**: for a Schur-split
   left $A$-module $V$ over a field $K$, `schurElem` $c_V = \omega_V(z_V)$ satisfies $z_V \cdot v =
   c_V \cdot v$, the character-sum identity $\sum_i \tau_V(b_i)\tau_V(b_i^\vee) = c_V \dim_K V$,
   the characteristic-free Casimir operator formula
   $\sum_i b_i^\vee \cdot \varphi(b_i \cdot v) = (\mathrm{tr}_K(\varphi) \cdot c_V) \cdot v$ for
   every $\varphi \in \mathrm{End}_K(V)$, and the projectivity equivalence
   $c_V \ne 0 \iff \mathrm{Projective}_A(V)$ valid in all characteristics.
3. **Primitive central idempotents and central character basis in split semisimple symmetric
   algebras**: over a semisimple symmetric $K$-algebra $(A, \tau)$, $c_V \ne 0$ for every
   Schur-split simple module $V$, $e_V = c_V^{-1} z_V$ (`primitiveCentralIdempotent`) is a block
   idempotent (`Ring.IsBlockIdempotent`), any exhaustive pairwise non-isomorphic Schur-split simple
   family yields `CompleteOrthogonalIdempotents` exhausting all block idempotents of $A$, and the
   central character elements $\{z_{V_j}\}$ form a $K$-basis (`centralCharElemBasis`) of
   `Subalgebra.center K A`.
4. **Nontrivial positive semisimple and modular non-projective witnesses**: $M_2(\mathbb{Q})$ on
   $\mathbb{Q}^2$ (`schurElem = 1`, `primitiveCentralIdempotent = 1`) and `DualNumber ℚ` on its
   residue module $\mathbb{Q}$ (`schurElem = 0`, `¬ Module.Projective (DualNumber ℚ) V`).

## Main declarations

* `LinearMap.IsSymmetrizingTrace.centralCharElem`,
  `LinearMap.IsSymmetrizingTrace.apply_centralCharElem_mul`,
  `LinearMap.IsSymmetrizingTrace.centralCharElem_mem_center`,
  `LinearMap.IsSymmetrizingTrace.centralCharElem_eq_of_basis`,
  `LinearMap.IsSymmetrizingTrace.centralCharElem_congr`,
  `LinearMap.IsSymmetrizingTrace.centralCharElem_smul_eq_zero_of_isEmpty_linearEquiv`.
* `LinearMap.IsSymmetrizingTrace.schurElem`,
  `LinearMap.IsSymmetrizingTrace.centralCharElem_smul_self`,
  `LinearMap.IsSymmetrizingTrace.schurElem_eq_of_basis`,
  `LinearMap.IsSymmetrizingTrace.schurElem_congr`,
  `LinearMap.IsSymmetrizingTrace.sum_repTrace_mul_repTrace_dualBasis_eq_schurElem_mul_finrank`,
  `LinearMap.IsSymmetrizingTrace.sum_dualBasis_smul_apply_smul_eq_trace_mul_schurElem`,
  `LinearMap.IsSymmetrizingTrace.schurElem_ne_zero_iff_projective`.
* `LinearMap.IsSymmetrizingTrace.schurElem_ne_zero_of_isSemisimpleRing`,
  `LinearMap.IsSymmetrizingTrace.primitiveCentralIdempotent`,
  `LinearMap.IsSymmetrizingTrace.isBlockIdempotent_primitiveCentralIdempotent`,
  `LinearMap.IsSymmetrizingTrace.completeOrthogonalIdempotents_primitiveCentralIdempotent`,
  `LinearMap.IsSymmetrizingTrace.setOf_isBlockIdempotent_eq_range_primitiveCentralIdempotent`,
  `LinearMap.IsSymmetrizingTrace.centralCharElemBasis`,
  `LinearMap.IsSymmetrizingTrace.exists_completeOrthogonalIdempotents_of_isSchurSplit`.
* `Matrix.schurElem_and_primitiveCentralIdempotent_fin_two_rat`,
  `DualNumber.not_projective_and_schurElem_eq_zero_rat`.

## References

* Yanbo Li, *Centers of symmetric cellular algebras*, arXiv:0911.4576 (2009) (source licensed
  under CC BY 3.0).
-/

public section

open scoped TensorProduct

universe u v w u' v' w'

namespace LinearMap.IsSymmetrizingTrace

/-! ### 1. Central character elements and Casimir intertwiners -/

section CentralCharElem

variable {R : Type u} {A : Type v} {ι : Type w} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]
  {τ : A →ₗ[R] R} (hτ : τ.IsSymmetrizingTrace)

/-- The **central character element** $z_V = \sum_{i \in \iota} \tau_V(b_i) b_i^\vee \in A$ attached
to a left $A$-module $V$, a finite $R$-basis $b$ of $A$, and a symmetrizing trace $\tau$. -/
noncomputable def centralCharElem (b : Module.Basis ι R A) (V : Type u')
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] : A :=
  ∑ i : ι, Algebra.repTrace R A V (b i) • hτ.dualBasis b i

theorem centralCharElem_def (b : Module.Basis ι R A) (V : Type u')
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] :
    hτ.centralCharElem b V = ∑ i : ι, Algebra.repTrace R A V (b i) • hτ.dualBasis b i := (rfl)

/-- Pairing `hτ.centralCharElem b V` against any $x \in A$ under $\tau$ recovers $\tau_V(x)$:
$\tau(z_V x) = \tau_V(x)$. -/
@[simp, grind =]
theorem apply_centralCharElem_mul (b : Module.Basis ι R A) (V : Type u')
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] (x : A) :
    τ (hτ.centralCharElem b V * x) = Algebra.repTrace R A V x := by
  rw [centralCharElem_def, Finset.sum_mul, map_sum]
  conv_rhs => rw [← b.sum_repr x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Algebra.smul_mul_assoc, map_smul, hτ.apply_dualBasis_mul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_comm]

/-- Pairing $x \in A$ on the left against `hτ.centralCharElem b V` under $\tau$ recovers
$\tau_V(x)$: $\tau(x z_V) = \tau_V(x)$. -/
@[simp, grind =]
theorem apply_mul_centralCharElem (b : Module.Basis ι R A) (V : Type u')
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] (x : A) :
    τ (x * hτ.centralCharElem b V) = Algebra.repTrace R A V x := by
  rw [hτ.apply_mul_comm, hτ.apply_centralCharElem_mul]

/-- The central character element $z_V$ belongs to the center `Subalgebra.center R A`. -/
theorem centralCharElem_mem_center (b : Module.Basis ι R A) (V : Type u')
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] :
    hτ.centralCharElem b V ∈ Subalgebra.center R A := by
  rw [Subalgebra.mem_center_iff]
  intro a
  refine hτ.eq_of_forall_apply_mul_eq_left fun x ↦ ?_
  calc
    τ ((a * hτ.centralCharElem b V) * x)
      = τ (a * (hτ.centralCharElem b V * x)) := by rw [mul_assoc]
    _ = τ ((hτ.centralCharElem b V * x) * a) := hτ.apply_mul_comm a _
    _ = τ (hτ.centralCharElem b V * (x * a)) := by rw [mul_assoc]
    _ = Algebra.repTrace R A V (x * a) := hτ.apply_centralCharElem_mul b V (x * a)
    _ = Algebra.repTrace R A V (a * x) := Algebra.repTrace_mul_comm x a
    _ = τ (hτ.centralCharElem b V * (a * x)) := (hτ.apply_centralCharElem_mul b V (a * x)).symm
    _ = τ ((hτ.centralCharElem b V * a) * x) := by rw [← mul_assoc]

/-- Basis invariance of `centralCharElem`: for any two finite $R$-bases $b$ and $b'$ of $A$,
`hτ.centralCharElem b V = hτ.centralCharElem b' V`. -/
theorem centralCharElem_eq_of_basis {κ : Type w'} [Fintype κ]
    (b : Module.Basis ι R A) (b' : Module.Basis κ R A) (V : Type u')
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V] :
    hτ.centralCharElem b V = hτ.centralCharElem b' V := by
  refine hτ.eq_of_forall_apply_mul_eq_left fun x ↦ ?_
  rw [hτ.apply_centralCharElem_mul, hτ.apply_centralCharElem_mul]

/-- Invariance of `centralCharElem` under $A$-linear equivalence $V \simeq_A W$. -/
theorem centralCharElem_congr (b : Module.Basis ι R A) {V : Type u'} {W : Type v'}
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]
    (e : V ≃ₗ[A] W) :
    hτ.centralCharElem b V = hτ.centralCharElem b W := by
  refine hτ.eq_of_forall_apply_mul_eq_left fun x ↦ ?_
  rw [hτ.apply_centralCharElem_mul, hτ.apply_centralCharElem_mul, Algebra.repTrace_congr e]

/-- Casimir intertwining linear map $V \to_A W$ sending
$v \mapsto \sum_{i \in \iota} f(b_i \cdot v) \cdot (b_i^\vee \cdot w)$ for $f \in V^*$ and
$w \in W$. -/
private noncomputable def casimirHom (b : Module.Basis ι R A)
    {V : Type u'} {W : Type v'}
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    [AddCommGroup W] [Module R W] [Module A W] [IsScalarTower R A W]
    (f : V →ₗ[R] R) (w : W) : V →ₗ[A] W where
  toFun v := ∑ i : ι, f (b i • v) • (hτ.dualBasis b i • w)
  map_add' v₁ v₂ := by simp only [smul_add, map_add, add_smul, Finset.sum_add_distrib]
  map_smul' a v := by
    rw [RingHom.id_apply, Finset.smul_sum]
    have : SMulCommClass R A W :=
      ⟨fun r a w ↦ by rw [← algebraMap_smul A r, ← algebraMap_smul A r, ← mul_smul, ← mul_smul,
        Algebra.commutes]⟩
    let Φ : A ⊗[R] A →ₗ[R] W := TensorProduct.lift <| LinearMap.mk₂ R
      (fun x y ↦ f (x • v) • (y • w))
      (fun _ _ _ ↦ by rw [add_smul, map_add, add_smul])
      (fun _ _ _ ↦ by rw [IsScalarTower.smul_assoc, map_smul, smul_eq_mul, mul_smul])
      (fun _ _ _ ↦ by rw [add_smul, smul_add])
      (fun _ _ _ ↦ by rw [IsScalarTower.smul_assoc, smul_comm])
    have heq := congrArg Φ (hτ.sum_mul_tmul_dualBasis_eq b a)
    simp only [map_sum, Φ, TensorProduct.lift.tmul, LinearMap.mk₂_apply] at heq
    calc
      ∑ i : ι, f (b i • (a • v)) • (hτ.dualBasis b i • w)
        = ∑ i : ι, f ((b i * a) • v) • (hτ.dualBasis b i • w) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]
      _ = ∑ i : ι, f (b i • v) • ((a * hτ.dualBasis b i) • w) := heq
      _ = ∑ i : ι, a • (f (b i • v) • (hτ.dualBasis b i • w)) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul, smul_comm]

private noncomputable def casimirLift {V : Type u'}
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    (φ : V →ₗ[R] V) (v : V) : A ⊗[R] A →ₗ[R] V :=
  TensorProduct.lift
    { toFun := fun x ↦
        { toFun := fun y ↦ x • φ (y • v)
          map_add' := fun _ _ ↦ by rw [add_smul, map_add, smul_add]
          map_smul' := fun _ _ ↦ by
            rw [RingHom.id_apply, IsScalarTower.smul_assoc, φ.map_smul, smul_comm] }
      map_add' := fun x₁ x₂ ↦ LinearMap.ext fun y ↦ add_smul x₁ x₂ (φ (y • v))
      map_smul' := fun r x ↦ LinearMap.ext fun y ↦ IsScalarTower.smul_assoc r x (φ (y • v)) }

/-- Casimir endomorphism $\Psi(\varphi) \in \mathrm{End}_A(V)$ attached to any $R$-linear map
$\varphi \in \mathrm{End}_R(V)$, sending
$v \mapsto \sum_{i \in \iota} b_i^\vee \cdot \varphi(b_i \cdot v)$. -/
private noncomputable def casimirEnd (b : Module.Basis ι R A) {V : Type u'}
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    (φ : V →ₗ[R] V) : Module.End A V where
  toFun v := ∑ i : ι, hτ.dualBasis b i • φ (b i • v)
  map_add' _ _ := by simp only [smul_add, map_add, Finset.sum_add_distrib]
  map_smul' a v := by
    rw [RingHom.id_apply, Finset.smul_sum]
    have heq := (congrArg (casimirLift (A := A) φ v) (hτ.sum_mul_dualBasis_tmul_eq b a)).symm
    simp only [map_sum, casimirLift, TensorProduct.lift.tmul] at heq
    calc
      ∑ i : ι, hτ.dualBasis b i • φ (b i • (a • v))
        = ∑ i : ι, hτ.dualBasis b i • φ ((b i * a) • v) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]
      _ = ∑ i : ι, (a * hτ.dualBasis b i) • φ (b i • v) := heq
      _ = ∑ i : ι, a • (hτ.dualBasis b i • φ (b i • v)) :=
          Finset.sum_congr rfl fun i _ ↦ mul_smul a (hτ.dualBasis b i) _

private theorem casimirEnd_comp_lsmul (b : Module.Basis ι R A) {V : Type u'}
    [AddCommGroup V] [Module R V] [Module A V] [IsScalarTower R A V]
    (a : A) (ψ : V →ₗ[R] V) :
    hτ.casimirEnd b (Algebra.lsmul R R V a ∘ₗ ψ) =
      hτ.casimirEnd b (ψ ∘ₗ Algebra.lsmul R R V a) := by
  ext v
  have heq := congrArg (casimirLift (A := A) ψ v) (hτ.sum_dualBasis_mul_tmul_eq b a)
  simp only [map_sum, casimirLift, TensorProduct.lift.tmul] at heq
  calc
    hτ.casimirEnd b (Algebra.lsmul R R V a ∘ₗ ψ) v
      = ∑ i : ι, (hτ.dualBasis b i * a) • ψ (b i • v) := by
        change ∑ i : ι, hτ.dualBasis b i • (a • ψ (b i • v)) = _
        exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
    _ = ∑ i : ι, hτ.dualBasis b i • ψ ((a * b i) • v) := heq
    _ = hτ.casimirEnd b (ψ ∘ₗ Algebra.lsmul R R V a) v := by
        change _ = ∑ i : ι, hτ.dualBasis b i • ψ (a • (b i • v))
        exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_smul]

end CentralCharElem

/-! ### 2. Geck–Pfeiffer Schur elements, Casimir operator identity, and projectivity -/

section SchurElement

variable {K : Type u} {A : Type v} {ι : Type w} [Field K] [Ring A] [Algebra K A] [Fintype ι]
  {τ : A →ₗ[K] K} (hτ : τ.IsSymmetrizingTrace)

/-- **Orthogonality of central character elements on non-isomorphic simple modules**: if $V$ is a
finite-dimensional simple left $A$-module and $W$ is any simple left $A$-module with
$V \not\simeq_A W$, then `hτ.centralCharElem b V` annihilates $W$. -/
theorem centralCharElem_smul_eq_zero_of_isEmpty_linearEquiv (b : Module.Basis ι K A)
    {V : Type u'} {W : Type v'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K V] [IsSimpleModule A V]
    [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W] [IsSimpleModule A W]
    (hne : IsEmpty (V ≃ₗ[A] W)) (w : W) :
    hτ.centralCharElem b V • w = 0 := by
  let e := Module.finBasis K V
  have htr : ∀ a : A, Algebra.repTrace K A V a = ∑ r : Fin (Module.finrank K V),
      e.coord r (a • e r) := fun a ↦ by
    rw [Algebra.repTrace_apply, LinearMap.trace_eq_matrix_trace K e, Matrix.trace]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, Algebra.lsmul_apply]
  have hzero : ∀ r : Fin (Module.finrank K V),
      hτ.casimirHom b (e.coord r) w (e r) = 0 := fun r ↦ by
    have hf : hτ.casimirHom b (e.coord r) w = 0 :=
      TauCeti.hom_eq_zero_of_isEmpty_linearEquiv hne _
    rw [hf, LinearMap.zero_apply]
  calc
    hτ.centralCharElem b V • w
      = ∑ i : ι, (∑ r : Fin (Module.finrank K V), e.coord r (b i • e r)) •
          (hτ.dualBasis b i • w) := by
        rw [centralCharElem_def, Finset.sum_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [htr (b i), IsScalarTower.smul_assoc]
    _ = ∑ r : Fin (Module.finrank K V), hτ.casimirHom b (e.coord r) w (e r) := by
        simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]; rfl
    _ = 0 := Finset.sum_eq_zero fun r _ ↦ hzero r

/-- The **Geck–Pfeiffer Schur element** $c_V \in K$ attached to a Schur-split left $A$-module $V$,
a finite $K$-basis $b$ of $A$, and a symmetrizing trace $\tau$, defined by evaluating the split
central character $\omega_V : Z_K(A) \to_K K$ on `hτ.centralCharElem b V`. -/
noncomputable def schurElem (b : Module.Basis ι K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) : K :=
  hV.centralCharacter ⟨hτ.centralCharElem b V, hτ.centralCharElem_mem_center b V⟩

theorem schurElem_def (b : Module.Basis ι K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    hτ.schurElem b hV =
      hV.centralCharacter ⟨hτ.centralCharElem b V, hτ.centralCharElem_mem_center b V⟩ := (rfl)

/-- Action of `centralCharElem` on a Schur-split module $V$: for every $v \in V$,
$z_V \cdot v = c_V \cdot v$. -/
@[grind =]
theorem centralCharElem_smul_self (b : Module.Basis ι K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) (v : V) :
    hτ.centralCharElem b V • v = hτ.schurElem b hV • v :=
  hV.smul_eq_centralCharacter_smul ⟨hτ.centralCharElem b V, hτ.centralCharElem_mem_center b V⟩ v

/-- Basis invariance of `schurElem`: for any two finite $K$-bases $b$ and $b'$ of $A$,
`hτ.schurElem b hV = hτ.schurElem b' hV`. -/
theorem schurElem_eq_of_basis {κ : Type w'} [Fintype κ]
    (b : Module.Basis ι K A) (b' : Module.Basis κ K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    hτ.schurElem b hV = hτ.schurElem b' hV := by
  rw [schurElem_def, schurElem_def]
  congr 1
  exact Subtype.ext (hτ.centralCharElem_eq_of_basis b b' V)

/-- Isomorphism invariance of `schurElem` along an $A$-linear equivalence $e : V \simeq_A W$. -/
theorem schurElem_congr (b : Module.Basis ι K A) {V : Type u'} {W : Type v'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W]
    (hV : Module.IsSchurSplit K A V) (e : V ≃ₗ[A] W) :
    hτ.schurElem b (hV.congr e) = hτ.schurElem b hV := by
  rw [schurElem_def, schurElem_def, hV.centralCharacter_congr e]
  congr 1
  exact Subtype.ext (hτ.centralCharElem_congr b e).symm

/-- **Geck–Pfeiffer character-sum identity**: for any finite-dimensional Schur-split $A$-module $V$,
$\sum_{i \in \iota} \tau_V(b_i)\,\tau_V(b_i^\vee) = c_V \cdot (\dim_K V : K)$. -/
theorem sum_repTrace_mul_repTrace_dualBasis_eq_schurElem_mul_finrank (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K V] (hV : Module.IsSchurSplit K A V) :
    ∑ i : ι, Algebra.repTrace K A V (b i) * Algebra.repTrace K A V (hτ.dualBasis b i) =
      hτ.schurElem b hV * (Module.finrank K V : K) := by
  calc
    ∑ i : ι, Algebra.repTrace K A V (b i) * Algebra.repTrace K A V (hτ.dualBasis b i)
      = Algebra.repTrace K A V (hτ.centralCharElem b V) := by
        rw [centralCharElem_def, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_eq_mul _ _).symm.trans (map_smul _ _ _).symm
    _ = LinearMap.trace K V (hτ.schurElem b hV • LinearMap.id) := by
        rw [Algebra.repTrace_apply]; congr 1; ext v
        exact hτ.centralCharElem_smul_self b hV v
    _ = hτ.schurElem b hV * (Module.finrank K V : K) := by
        rw [map_smul, LinearMap.trace_id, smul_eq_mul]

/-- Any $K$-linear trace functional $c : \mathrm{End}_K(V) \to_K K$ satisfying
$c(S \circ T) = c(T \circ S)$ for all $S, T$ on a finite-dimensional $K$-vector space $V$ with a
nonempty basis $e$ satisfies $c(\varphi) = c(E_{i_0, i_0}) \cdot \mathrm{tr}_K(\varphi)$. -/
private theorem end_trace_functional_eq_mul_trace {m : Type*} [Finite m]
    {V : Type u'} [AddCommGroup V] [Module K V] (e : Module.Basis m K V) (i₀ : m)
    {c : Module.End K V →ₗ[K] K} (hcomm : ∀ S T : Module.End K V, c (S ∘ₗ T) = c (T ∘ₗ S))
    (φ : Module.End K V) :
    c φ = c ((e.coord i₀).smulRight (e i₀)) * LinearMap.trace K V φ := by
  classical
  let _ := Fintype.ofFinite m
  let E : m → m → Module.End K V := fun p q ↦ (e.coord q).smulRight (e p)
  have hcomp : ∀ p q r s : m, E p q ∘ₗ E r s = if q = r then E p s else 0 := fun p q r s ↦ by
    ext v
    simp only [E, LinearMap.comp_apply, LinearMap.smulRight_apply, map_smul,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    by_cases hqr : q = r
    · subst hqr; simp
    · simp [hqr]
  have hc_off : ∀ p q : m, p ≠ q → c (E p q) = 0 := fun p q hpq ↦ by
    have h1 : E p p ∘ₗ E p q = E p q := by rw [hcomp, ite_eq_left rfl]
    have h2 : E p q ∘ₗ E p p = 0 := by rw [hcomp, ite_eq_right hpq.symm]
    have hc := hcomm (E p p) (E p q)
    rw [h1, h2, map_zero] at hc; exact hc
  have hc_diag : ∀ p : m, c (E p p) = c (E i₀ i₀) := fun p ↦ by
    have h1 : E p i₀ ∘ₗ E i₀ p = E p p := by rw [hcomp, ite_eq_left rfl]
    have h2 : E i₀ p ∘ₗ E p i₀ = E i₀ i₀ := by rw [hcomp, ite_eq_left rfl]
    have hc := hcomm (E p i₀) (E i₀ p)
    rwa [h1, h2] at hc
  have hφ_sum : φ = ∑ p : m, ∑ q : m, e.repr (φ (e q)) p • E p q := by
    apply e.ext; intro r
    simp only [E, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    conv_lhs => rw [← e.sum_repr (φ (e r))]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_eq_single r]
    · simp
    · intro q _ hqr; simp [hqr]
    · intro hr; exact (hr (Finset.mem_univ r)).elim
  have : Module.Free K V := Module.Free.of_basis e
  have : Module.Finite K V := Module.Finite.of_basis e
  conv_lhs => rw [hφ_sum]
  rw [map_sum, LinearMap.trace_eq_matrix_trace K e, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum, Finset.sum_eq_single p]
  · rw [map_smul, hc_diag p, smul_eq_mul, Matrix.diag_apply, LinearMap.toMatrix_apply, mul_comm]
  · intro q _ hqp; rw [map_smul, hc_off p q hqp.symm, smul_zero]
  · intro hp; exact (hp (Finset.mem_univ p)).elim

/-- **Casimir operator identity on a finite-dimensional Schur-split module**: for EVERY $K$-linear
endomorphism $\varphi \in \mathrm{End}_K(V)$ and every $v \in V$,
$\sum_{i \in \iota} b_i^\vee \cdot \varphi(b_i \cdot v) =
(\mathrm{tr}_K(\varphi) \cdot c_V) \cdot v$. -/
theorem sum_dualBasis_smul_apply_smul_eq_trace_mul_schurElem (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K V] (hV : Module.IsSchurSplit K A V) (φ : Module.End K V) (v : V) :
    ∑ i : ι, hτ.dualBasis b i • φ (b i • v) =
      (LinearMap.trace K V φ * hτ.schurElem b hV) • v := by
  have := hV.nontrivial
  let e := Module.finBasis K V
  let i₀ : Fin (Module.finrank K V) := ⟨0, Module.finrank_pos⟩
  let c : Module.End K V →ₗ[K] K :=
    { toFun := fun ψ ↦ hV.endAlgEquiv.symm (hτ.casimirEnd b ψ)
      map_add' := fun ψ₁ ψ₂ ↦ by
        have h : hτ.casimirEnd b (ψ₁ + ψ₂) = hτ.casimirEnd b ψ₁ + hτ.casimirEnd b ψ₂ := by
          ext x; simp [casimirEnd, Finset.sum_add_distrib, smul_add]
        rw [h, map_add]
      map_smul' := fun r ψ ↦ by
        have h : hτ.casimirEnd b (r • ψ) = r • hτ.casimirEnd b ψ := by
          ext x
          change ∑ i : ι, hτ.dualBasis b i • (r • ψ (b i • x)) =
            r • ∑ i : ι, hτ.dualBasis b i • ψ (b i • x)
          rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ smul_comm _ _ _
        rw [h, map_smul, RingHom.id_apply] }
  have hc_smul : ∀ (ψ : Module.End K V) (x : V), ∑ i : ι, hτ.dualBasis b i • ψ (b i • x) =
      c ψ • x := fun ψ x ↦ (hV.endAlgEquiv_symm_smul (hτ.casimirEnd b ψ) x).symm
  have hc_comm : ∀ S T : Module.End K V, c (S ∘ₗ T) = c (T ∘ₗ S) := fun S T ↦ by
    obtain ⟨a, rfl⟩ := hV.lsmul_surjective S
    change hV.endAlgEquiv.symm (hτ.casimirEnd b (Algebra.lsmul K K V a ∘ₗ T)) =
      hV.endAlgEquiv.symm (hτ.casimirEnd b (T ∘ₗ Algebra.lsmul K K V a))
    rw [hτ.casimirEnd_comp_lsmul b a T]
  have hc_val : ∀ ψ : Module.End K V,
      c ψ = c ((e.coord i₀).smulRight (e i₀)) * LinearMap.trace K V ψ :=
    end_trace_functional_eq_mul_trace e i₀ hc_comm
  have hc_i₀ : c ((e.coord i₀).smulRight (e i₀)) = hτ.schurElem b hV := by
    have htr : ∀ a : A, Algebra.repTrace K A V a = ∑ r : Fin (Module.finrank K V),
        e.coord r (a • e r) := fun a ↦ by
      rw [Algebra.repTrace_apply, LinearMap.trace_eq_matrix_trace K e, Matrix.trace]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
        Algebra.lsmul_apply]
    have hz : hτ.centralCharElem b V • e i₀ = c ((e.coord i₀).smulRight (e i₀)) • e i₀ := by
      calc
        hτ.centralCharElem b V • e i₀
          = ∑ i : ι, (∑ r : Fin (Module.finrank K V), e.coord r (b i • e r)) •
              (hτ.dualBasis b i • e i₀) := by
            rw [centralCharElem_def, Finset.sum_smul]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [htr (b i), IsScalarTower.smul_assoc]
        _ = ∑ r : Fin (Module.finrank K V),
              ∑ i : ι, hτ.dualBasis b i • (((e.coord r).smulRight (e i₀)) (b i • e r)) := by
            simp_rw [Finset.sum_smul]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
            rw [LinearMap.smulRight_apply, smul_comm]
        _ = ∑ r : Fin (Module.finrank K V),
              c ((e.coord r).smulRight (e i₀)) • e r :=
            Finset.sum_congr rfl fun r _ ↦ hc_smul _ (e r)
        _ = c ((e.coord i₀).smulRight (e i₀)) • e i₀ := by
            rw [Finset.sum_eq_single i₀]
            · intro r _ hri₀
              rw [hc_val, LinearMap.trace_smulRight, Module.Basis.coord_apply,
                Module.Basis.repr_self, Finsupp.single_eq_of_ne hri₀, mul_zero, zero_smul]
            · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
    have hself := hτ.centralCharElem_smul_self b hV (e i₀)
    rw [hz] at hself
    exact smul_left_injective K (e.ne_zero i₀) hself
  rw [hc_smul φ v, hc_val φ, hc_i₀, mul_comm]

/-- **Characteristic-free projectivity criterion via the Schur element**: for a finite-dimensional
Schur-split simple left $A$-module $V$ over a symmetric $K$-algebra $(A, \tau)$, $V$ is projective
over $A$ if and only if its Schur element `hτ.schurElem b hV` is nonzero. -/
theorem schurElem_ne_zero_iff_projective (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [FiniteDimensional K V] (hV : Module.IsSchurSplit K A V) :
    hτ.schurElem b hV ≠ 0 ↔ Module.Projective A V := by
  have := hV.isSimpleModule
  have := hV.nontrivial
  let e := Module.finBasis K V
  let i₀ : Fin (Module.finrank K V) := ⟨0, Module.finrank_pos⟩
  let p : A →ₗ[A] V := LinearMap.toSpanSingleton A V (e i₀)
  have hp_smul : ∀ (r : K) (x : A), p (r • x) = r • p x := fun r x ↦ by
    change (r • x) • e i₀ = r • (x • e i₀)
    exact IsScalarTower.smul_assoc r x (e i₀)
  refine ⟨fun hc ↦ ?_, fun hproj ↦ ?_⟩
  · let s : V →ₗ[A] A := (hτ.schurElem b hV)⁻¹ • hτ.casimirHom b (e.coord i₀) (1 : A)
    have hps : p.comp s = LinearMap.id := by
      ext v
      have h1 : p (s v) = (hτ.schurElem b hV)⁻¹ •
          ∑ i : ι, hτ.dualBasis b i • (((e.coord i₀).smulRight (e i₀)) (b i • v)) := by
        change p ((hτ.schurElem b hV)⁻¹ • ∑ i : ι, e.coord i₀ (b i • v) •
          (hτ.dualBasis b i • (1 : A))) = _
        rw [hp_smul, map_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hp_smul, smul_eq_mul, mul_one,
          LinearMap.toSpanSingleton_apply, LinearMap.smulRight_apply]
        rw [← algebraMap_smul A (e.coord i₀ (b i • v)) (hτ.dualBasis b i • e i₀),
          ← algebraMap_smul A (e.coord i₀ (b i • v)) (e i₀),
          ← mul_smul, ← mul_smul, Algebra.commutes]
      rw [LinearMap.comp_apply, h1, hτ.sum_dualBasis_smul_apply_smul_eq_trace_mul_schurElem b hV,
        LinearMap.trace_smulRight, Module.Basis.coord_apply, Module.Basis.repr_self,
        Finsupp.single_eq_same, one_mul, inv_smul_smul₀ hc, LinearMap.id_apply]
    exact Module.Projective.of_split s p hps
  · have hp_surj : Function.Surjective p := by
      rw [← LinearMap.range_eq_top]
      refine (eq_bot_or_eq_top (LinearMap.range p)).resolve_left fun hbot ↦ e.ne_zero i₀ ?_
      have hmem : p 1 ∈ LinearMap.range p := LinearMap.mem_range_self p 1
      rw [hbot, Submodule.mem_bot] at hmem
      simpa [p] using hmem
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp_surj
    let sK : V →ₗ[K] A :=
      { toFun := s
        map_add' := map_add s
        map_smul' := fun r v ↦ by
          rw [RingHom.id_apply, ← algebraMap_smul A r v, s.map_smul, smul_eq_mul,
            ← Algebra.smul_def] }
    let g : V →ₗ[K] K := τ ∘ₗ sK
    let φ : Module.End K V := g.smulRight (e i₀)
    have hid : (1 : K) • e i₀ = (LinearMap.trace K V φ * hτ.schurElem b hV) • e i₀ := by
      rw [one_smul]
      calc
        e i₀ = p (s (e i₀)) := (LinearMap.congr_fun hs (e i₀)).symm
        _ = s (e i₀) • e i₀ := rfl
        _ = (∑ i : ι, τ (b i * s (e i₀)) • hτ.dualBasis b i) • e i₀ := by
            conv_lhs => rw [← hτ.sum_apply_self_mul_dualBasis b (s (e i₀))]
        _ = ∑ i : ι, hτ.dualBasis b i • φ (b i • e i₀) := by
            rw [Finset.sum_smul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hbs : b i * s (e i₀) = s (b i • e i₀) := (s.map_smul (b i) (e i₀)).symm
            rw [hbs, IsScalarTower.smul_assoc,
              ← algebraMap_smul A (τ (s (b i • e i₀))) (hτ.dualBasis b i • e i₀),
              ← mul_smul, Algebra.commutes, mul_smul, algebraMap_smul]
            rfl
        _ = (LinearMap.trace K V φ * hτ.schurElem b hV) • e i₀ :=
            hτ.sum_dualBasis_smul_apply_smul_eq_trace_mul_schurElem b hV φ (e i₀)
    have hmul : 1 = LinearMap.trace K V φ * hτ.schurElem b hV :=
      smul_left_injective K (e.ne_zero i₀) hid
    intro h0; rw [h0, mul_zero] at hmul; exact one_ne_zero hmul

end SchurElement

/-! ### 3. Geck–Pfeiffer primitive central idempotents in split semisimple symmetric algebras -/

section SemisimpleIdempotents

variable {K : Type u} {A : Type v} {ι : Type w} [Field K] [Ring A] [Algebra K A] [Fintype ι]
  {τ : A →ₗ[K] K} (hτ : τ.IsSymmetrizingTrace)

/-- Over a semisimple symmetric $K$-algebra $(A, \tau)$, the Schur element of every Schur-split
simple left $A$-module $V$ is nonzero. -/
theorem schurElem_ne_zero_of_isSemisimpleRing [IsSemisimpleRing A] (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    hτ.schurElem b hV ≠ 0 := by
  have : Module.Finite K A := Module.Finite.of_basis b
  have := hV.isSimpleModule
  have : FiniteDimensional K V :=
    Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := K) (A := A) V
  exact (hτ.schurElem_ne_zero_iff_projective b hV).mpr
    (Module.projective_of_isSemisimpleRing A V)

/-- The **primitive central idempotent** $e_V = c_V^{-1} z_V \in Z_K(A)$ attached to a Schur-split
simple left $A$-module $V$ over $(A, \tau)$. -/
noncomputable def primitiveCentralIdempotent (b : Module.Basis ι K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) : A :=
  (hτ.schurElem b hV)⁻¹ • hτ.centralCharElem b V

theorem primitiveCentralIdempotent_def (b : Module.Basis ι K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    hτ.primitiveCentralIdempotent b hV = (hτ.schurElem b hV)⁻¹ • hτ.centralCharElem b V := (rfl)

/-- `primitiveCentralIdempotent` belongs to `Subalgebra.center K A`. -/
theorem primitiveCentralIdempotent_mem_center (b : Module.Basis ι K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    hτ.primitiveCentralIdempotent b hV ∈ Subalgebra.center K A :=
  Subalgebra.smul_mem _ (hτ.centralCharElem_mem_center b V) _

/-- Basis invariance of `primitiveCentralIdempotent`. -/
theorem primitiveCentralIdempotent_eq_of_basis {κ : Type w'} [Fintype κ]
    (b : Module.Basis ι K A) (b' : Module.Basis κ K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    hτ.primitiveCentralIdempotent b hV = hτ.primitiveCentralIdempotent b' hV := by
  rw [primitiveCentralIdempotent_def, primitiveCentralIdempotent_def,
    hτ.schurElem_eq_of_basis b b' hV, hτ.centralCharElem_eq_of_basis b b' V]

/-- Isomorphism invariance of `primitiveCentralIdempotent`. -/
theorem primitiveCentralIdempotent_congr (b : Module.Basis ι K A) {V : Type u'} {W : Type v'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W]
    (hV : Module.IsSchurSplit K A V) (e : V ≃ₗ[A] W) :
    hτ.primitiveCentralIdempotent b (hV.congr e) = hτ.primitiveCentralIdempotent b hV := by
  rw [primitiveCentralIdempotent_def, primitiveCentralIdempotent_def,
    hτ.schurElem_congr b hV e, (hτ.centralCharElem_congr b e).symm]

/-- `hτ.primitiveCentralIdempotent b hV` acts as $0$ on every simple left $A$-module $W$ with
$V \not\simeq_A W$. -/
theorem primitiveCentralIdempotent_smul_of_isEmpty_linearEquiv (b : Module.Basis ι K A)
    {V : Type u'} {W : Type v'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V)
    [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W] [IsSimpleModule A W]
    (hne : IsEmpty (V ≃ₗ[A] W)) (w : W) :
    hτ.primitiveCentralIdempotent b hV • w = 0 := by
  have : Module.Finite K A := Module.Finite.of_basis b
  have := hV.isSimpleModule
  have : FiniteDimensional K V :=
    Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := K) (A := A) V
  rw [primitiveCentralIdempotent_def, IsScalarTower.smul_assoc,
    hτ.centralCharElem_smul_eq_zero_of_isEmpty_linearEquiv b hne, smul_zero]

section Semisimple

variable [IsSemisimpleRing A]

/-- In a semisimple symmetric $K$-algebra $(A, \tau)$, `hτ.primitiveCentralIdempotent b hV` acts as
the identity on $V$. -/
@[simp, grind =]
theorem primitiveCentralIdempotent_smul_self (b : Module.Basis ι K A) {V : Type u'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) (v : V) :
    hτ.primitiveCentralIdempotent b hV • v = v := by
  rw [primitiveCentralIdempotent_def, IsScalarTower.smul_assoc, hτ.centralCharElem_smul_self b hV,
    inv_smul_smul₀ (hτ.schurElem_ne_zero_of_isSemisimpleRing b hV)]

private theorem eq_zero_of_forall_simple_ideal_smul_eq_zero {z : A}
    (hz : z ∈ Subalgebra.center K A)
    (hx : ∀ S : Submodule A A, IsSimpleModule A S → ∀ m : S, z • m = 0) : z = 0 := by
  let L : Submodule A A :=
    { carrier := {y : A | z * y = 0}
      add_mem' := fun {u v} hu hv ↦ by change z * (u + v) = 0; rw [mul_add, hu, hv, add_zero]
      zero_mem' := mul_zero z
      smul_mem' := fun a y hy ↦ by
        change z * (a * y) = 0
        rw [← mul_assoc, ← Subalgebra.mem_center_iff.mp hz a, mul_assoc, hy, mul_zero] }
  have htop : (⊤ : Submodule A A) ≤ L := by
    rw [← IsSemisimpleModule.sSup_simples_eq_top A A]
    exact sSup_le fun S hS y hy ↦ congrArg Subtype.val (hx S hS ⟨y, hy⟩)
  have h1 : z * 1 = 0 := htop (Submodule.mem_top : (1 : A) ∈ ⊤)
  exact (mul_one z).symm.trans h1

/-- Over a semisimple symmetric $K$-algebra, every central element $z \in Z_K(A)$ multiplies
`hτ.primitiveCentralIdempotent b hV` by its central character scalar $\omega_V(z)$:
$z \cdot e_V = \omega_V(z) \cdot e_V$. -/
theorem mul_primitiveCentralIdempotent_eq_centralCharacter_smul (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) (z : Subalgebra.center K A) :
    (z : A) * hτ.primitiveCentralIdempotent b hV =
      hV.centralCharacter z • hτ.primitiveCentralIdempotent b hV := by
  have := hV.isSimpleModule
  refine sub_eq_zero.mp (eq_zero_of_forall_simple_ideal_smul_eq_zero (K := K)
    (Subalgebra.sub_mem _ (Subalgebra.mul_mem _ z.property
      (hτ.primitiveCentralIdempotent_mem_center b hV))
      (Subalgebra.smul_mem _ (hτ.primitiveCentralIdempotent_mem_center b hV) _)) fun S hS m ↦ ?_)
  have : IsScalarTower K A S := Submodule.isScalarTower S
  rw [sub_smul, mul_smul, IsScalarTower.smul_assoc]
  by_cases hiso : Nonempty (V ≃ₗ[A] S)
  · obtain ⟨e⟩ := hiso
    have hm1 : hτ.primitiveCentralIdempotent b hV • m = m := by
      rw [← hτ.primitiveCentralIdempotent_congr b hV e]
      exact hτ.primitiveCentralIdempotent_smul_self b (hV.congr e) m
    rw [hm1, ← hV.centralCharacter_congr e, (hV.congr e).smul_eq_centralCharacter_smul z m,
      sub_self]
  · have hne : IsEmpty (V ≃ₗ[A] S) := not_nonempty_iff.mp hiso
    have hm0 : hτ.primitiveCentralIdempotent b hV • m = 0 :=
      hτ.primitiveCentralIdempotent_smul_of_isEmpty_linearEquiv b hV hne m
    rw [hm0, smul_zero, smul_zero, sub_self]

/-- `primitiveCentralIdempotent` is idempotent. -/
theorem isIdempotentElem_primitiveCentralIdempotent (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    IsIdempotentElem (hτ.primitiveCentralIdempotent b hV) := by
  let eV : Subalgebra.center K A :=
    ⟨hτ.primitiveCentralIdempotent b hV, hτ.primitiveCentralIdempotent_mem_center b hV⟩
  have hchar : hV.centralCharacter eV = 1 :=
    hV.centralCharacter_eq_of_smul_eq fun v ↦ by
      simpa only [one_smul] using hτ.primitiveCentralIdempotent_smul_self b hV v
  change (eV : A) * hτ.primitiveCentralIdempotent b hV = hτ.primitiveCentralIdempotent b hV
  rw [hτ.mul_primitiveCentralIdempotent_eq_centralCharacter_smul b hV eV, hchar, one_smul]

/-- `primitiveCentralIdempotent` belongs to `TauCeti.centralIdempotents A`. -/
theorem primitiveCentralIdempotent_mem_centralIdempotents (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    hτ.primitiveCentralIdempotent b hV ∈ TauCeti.centralIdempotents A :=
  TauCeti.mem_centralIdempotents.mpr
    ⟨hτ.isIdempotentElem_primitiveCentralIdempotent b hV,
      Subring.mem_center_iff.mpr
        (Subalgebra.mem_center_iff.mp (hτ.primitiveCentralIdempotent_mem_center b hV))⟩

/-- `primitiveCentralIdempotent` is nonzero. -/
theorem primitiveCentralIdempotent_ne_zero (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    hτ.primitiveCentralIdempotent b hV ≠ 0 := by
  have := hV.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  intro h0
  have hv1 := hτ.primitiveCentralIdempotent_smul_self b hV v
  rw [h0, zero_smul] at hv1
  exact hv hv1.symm

/-- **Geck–Pfeiffer block idempotent theorem**: in a semisimple symmetric $K$-algebra $(A, \tau)$,
`hτ.primitiveCentralIdempotent b hV` is a block idempotent (`Ring.IsBlockIdempotent`) of $A$. -/
theorem isBlockIdempotent_primitiveCentralIdempotent (b : Module.Basis ι K A)
    {V : Type u'} [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V) :
    Ring.IsBlockIdempotent (hτ.primitiveCentralIdempotent b hV) := by
  refine ⟨hτ.primitiveCentralIdempotent_mem_centralIdempotents b hV,
    hτ.primitiveCentralIdempotent_ne_zero b hV, fun c₁ c₂ hc₁ _ h12 hsum ↦ ?_⟩
  let z₁ : Subalgebra.center K A :=
    ⟨c₁, Subalgebra.mem_center_iff.mpr (Subring.mem_center_iff.mp
      (TauCeti.mem_centralIdempotents.mp hc₁).2)⟩
  have hz₁_idem : IsIdempotentElem z₁ :=
    Subtype.ext (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁).eq
  have hidem₁ : IsIdempotentElem (hV.centralCharacter z₁) := hz₁_idem.map hV.centralCharacter
  have hmul₁ : c₁ * hτ.primitiveCentralIdempotent b hV = c₁ := by
    rw [← hsum, mul_add, (TauCeti.isIdempotentElem_of_mem_centralIdempotents hc₁).eq, h12, add_zero]
  have hsc : c₁ = hV.centralCharacter z₁ • hτ.primitiveCentralIdempotent b hV :=
    hmul₁.symm.trans (hτ.mul_primitiveCentralIdempotent_eq_centralCharacter_smul b hV z₁)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hidem₁ with h0 | h1
  · left; rw [hsc, h0, zero_smul]
  · right
    rw [hsc, h1, one_smul] at hsum
    exact add_left_cancel (hsum.trans (add_zero _).symm)

/-- Orthogonality of `primitiveCentralIdempotent` for non-isomorphic Schur-split simple modules. -/
theorem primitiveCentralIdempotent_mul_eq_zero_of_isEmpty_linearEquiv (b : Module.Basis ι K A)
    {V : Type u'} {W : Type v'}
    [AddCommGroup V] [Module K V] [Module A V] [IsScalarTower K A V]
    (hV : Module.IsSchurSplit K A V)
    [AddCommGroup W] [Module K W] [Module A W] [IsScalarTower K A W]
    (hW : Module.IsSchurSplit K A W)
    (hne : IsEmpty (V ≃ₗ[A] W)) :
    hτ.primitiveCentralIdempotent b hV * hτ.primitiveCentralIdempotent b hW = 0 := by
  have := hW.isSimpleModule
  let eV : Subalgebra.center K A :=
    ⟨hτ.primitiveCentralIdempotent b hV, hτ.primitiveCentralIdempotent_mem_center b hV⟩
  have hchar : hW.centralCharacter eV = 0 :=
    hW.centralCharacter_eq_of_smul_eq fun w ↦ by
      simpa only [zero_smul] using
        hτ.primitiveCentralIdempotent_smul_of_isEmpty_linearEquiv b hV hne w
  change (eV : A) * hτ.primitiveCentralIdempotent b hW = 0
  rw [hτ.mul_primitiveCentralIdempotent_eq_centralCharacter_smul b hW eV, hchar, zero_smul]

/-- **Completeness of Geck–Pfeiffer primitive central idempotents**: for any finite pairwise
non-isomorphic family $\{V_j\}_{j \in \kappa}$ of Schur-split simple left $A$-modules exhausting
all simple left ideals of $A$, `(fun j ↦ hτ.primitiveCentralIdempotent b (hVj j))` forms a
`CompleteOrthogonalIdempotents` family in $A$. -/
theorem completeOrthogonalIdempotents_primitiveCentralIdempotent {κ : Type w'} [Fintype κ]
    (b : Module.Basis ι K A) {V : κ → Type u'}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] [∀ j, Module A (V j)]
    [∀ j, IsScalarTower K A (V j)]
    (hVj : ∀ j : κ, Module.IsSchurSplit K A (V j))
    (hnoniso : Pairwise fun j₁ j₂ ↦ IsEmpty (V j₁ ≃ₗ[A] V j₂))
    (hexh : ∀ I : Submodule A A, IsSimpleModule A I → ∃ j : κ, Nonempty (I ≃ₗ[A] V j)) :
    CompleteOrthogonalIdempotents fun j : κ ↦ hτ.primitiveCentralIdempotent b (hVj j) := by
  refine CompleteOrthogonalIdempotents.iff_ortho_complete.mpr
    ⟨fun j₁ j₂ hj ↦ hτ.primitiveCentralIdempotent_mul_eq_zero_of_isEmpty_linearEquiv b
      (hVj j₁) (hVj j₂) (hnoniso hj), ?_⟩
  refine sub_eq_zero.mp (eq_zero_of_forall_simple_ideal_smul_eq_zero (K := K)
    (Subalgebra.sub_mem _ (Subalgebra.sum_mem _ fun j _ ↦
      hτ.primitiveCentralIdempotent_mem_center b (hVj j)) (Subalgebra.one_mem _)) fun S hS m ↦ ?_)
  have : IsSimpleModule A S := hS
  have : IsScalarTower K A S := Submodule.isScalarTower S
  obtain ⟨j₀, ⟨e₀⟩⟩ := hexh S hS
  rw [sub_smul, one_smul, Finset.sum_smul, Finset.sum_eq_single j₀]
  · have hm1 : hτ.primitiveCentralIdempotent b (hVj j₀) • m = m := by
      rw [← hτ.primitiveCentralIdempotent_congr b (hVj j₀) e₀.symm]
      exact hτ.primitiveCentralIdempotent_smul_self b ((hVj j₀).congr e₀.symm) m
    rw [hm1, sub_self]
  · intro j _ hjj₀
    have hne : IsEmpty (V j ≃ₗ[A] S) :=
      ⟨fun f ↦ (hnoniso hjj₀).false (f.trans e₀)⟩
    exact hτ.primitiveCentralIdempotent_smul_of_isEmpty_linearEquiv b (hVj j) hne m
  · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim

/-- **Exhaustive classification of block idempotents**: for any finite pairwise non-isomorphic
family $\{V_j\}_{j \in \kappa}$ of Schur-split simple left $A$-modules exhausting all simple left
ideals of $A$, the set of all block idempotents of $A$ equals the range of
`fun j ↦ hτ.primitiveCentralIdempotent b (hVj j)`. -/
theorem setOf_isBlockIdempotent_eq_range_primitiveCentralIdempotent {κ : Type w'} [Finite κ]
    (b : Module.Basis ι K A) {V : κ → Type u'}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] [∀ j, Module A (V j)]
    [∀ j, IsScalarTower K A (V j)]
    (hVj : ∀ j : κ, Module.IsSchurSplit K A (V j))
    (hnoniso : Pairwise fun j₁ j₂ ↦ IsEmpty (V j₁ ≃ₗ[A] V j₂))
    (hexh : ∀ I : Submodule A A, IsSimpleModule A I → ∃ j : κ, Nonempty (I ≃ₗ[A] V j)) :
    {x : A | Ring.IsBlockIdempotent x} =
      Set.range (fun j : κ ↦ hτ.primitiveCentralIdempotent b (hVj j)) := by
  let _ := Fintype.ofFinite κ
  exact (hτ.completeOrthogonalIdempotents_primitiveCentralIdempotent b hVj hnoniso
    hexh).setOf_isBlockIdempotent_eq_range fun j ↦
      hτ.isBlockIdempotent_primitiveCentralIdempotent b (hVj j)

/-- **Central character basis of the center $Z_K(A)$**: for any finite pairwise non-isomorphic
family $\{V_j\}_{j \in \kappa}$ of Schur-split simple left $A$-modules exhausting all simple left
ideals of $A$, the central character elements $\{z_{V_j}\}_{j \in \kappa}$ form a $K$-basis of
`Subalgebra.center K A`. -/
noncomputable def centralCharElemBasis {κ : Type w'} [Fintype κ]
    (b : Module.Basis ι K A) {V : κ → Type u'}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] [∀ j, Module A (V j)]
    [∀ j, IsScalarTower K A (V j)]
    (hVj : ∀ j : κ, Module.IsSchurSplit K A (V j))
    (hnoniso : Pairwise fun j₁ j₂ ↦ IsEmpty (V j₁ ≃ₗ[A] V j₂))
    (hexh : ∀ I : Submodule A A, IsSimpleModule A I → ∃ j : κ, Nonempty (I ≃ₗ[A] V j)) :
    Module.Basis κ K (Subalgebra.center K A) := by
  let zFam : κ → Subalgebra.center K A := fun j ↦
    ⟨hτ.centralCharElem b (V j), hτ.centralCharElem_mem_center b (V j)⟩
  have hcomp := hτ.completeOrthogonalIdempotents_primitiveCentralIdempotent b hVj hnoniso hexh
  have hdecomp : ∀ z : Subalgebra.center K A,
      z = ∑ j : κ, ((hτ.schurElem b (hVj j))⁻¹ * (hVj j).centralCharacter z) • zFam j := fun z ↦ by
    apply Subtype.ext
    calc
      (z : A) = (z : A) * ∑ j : κ, hτ.primitiveCentralIdempotent b (hVj j) := by
          rw [hcomp.complete, mul_one]
      _ = ∑ j : κ, (z : A) * hτ.primitiveCentralIdempotent b (hVj j) := Finset.mul_sum _ _ _
      _ = ∑ j : κ, ((hτ.schurElem b (hVj j))⁻¹ * (hVj j).centralCharacter z) •
            hτ.centralCharElem b (V j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hτ.mul_primitiveCentralIdempotent_eq_centralCharacter_smul b (hVj j) z,
            primitiveCentralIdempotent_def, smul_smul, mul_comm]
      _ = ((∑ j : κ, ((hτ.schurElem b (hVj j))⁻¹ * (hVj j).centralCharacter z) • zFam j :
            Subalgebra.center K A) : A) := by
          simpa only [Subalgebra.coe_val, SetLike.val_smul] using
            (map_sum (Subalgebra.center K A).val
              (fun j : κ ↦ ((hτ.schurElem b (hVj j))⁻¹ * (hVj j).centralCharacter z) • zFam j)
              Finset.univ).symm
  have hlin : LinearIndependent K zFam := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j₀
    have heval := congrArg ((hVj j₀).centralCharacter) hg
    rw [map_zero, map_sum, Finset.sum_eq_single j₀] at heval
    · rw [AlgHom.map_smul_of_tower, smul_eq_mul] at heval
      exact (mul_eq_zero.mp heval).resolve_right
        (hτ.schurElem_ne_zero_of_isSemisimpleRing b (hVj j₀))
    · intro j _ hjj₀
      rw [AlgHom.map_smul_of_tower, smul_eq_mul]
      have hchar0 : (hVj j₀).centralCharacter (zFam j) = 0 := by
        have := (hVj j₀).isSimpleModule
        have : Module.Finite K A := Module.Finite.of_basis b
        have := (hVj j).isSimpleModule
        have : FiniteDimensional K (V j) :=
          Algebra.IsSchurSplit.finiteDimensional_of_isSimpleModule (k := K) (A := A) (V j)
        exact (hVj j₀).centralCharacter_eq_of_smul_eq fun v ↦ by
          simpa only [zero_smul] using
            hτ.centralCharElem_smul_eq_zero_of_isEmpty_linearEquiv b (hnoniso hjj₀) v
      rw [hchar0, mul_zero]
    · intro hj₀; exact (hj₀ (Finset.mem_univ j₀)).elim
  exact Module.Basis.mk hlin fun z _ ↦ hdecomp z ▸ Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self j))

@[simp, grind =]
theorem coe_centralCharElemBasis_apply {κ : Type w'} [Fintype κ]
    (b : Module.Basis ι K A) {V : κ → Type u'}
    [∀ j, AddCommGroup (V j)] [∀ j, Module K (V j)] [∀ j, Module A (V j)]
    [∀ j, IsScalarTower K A (V j)]
    (hVj : ∀ j : κ, Module.IsSchurSplit K A (V j))
    (hnoniso : Pairwise fun j₁ j₂ ↦ IsEmpty (V j₁ ≃ₗ[A] V j₂))
    (hexh : ∀ I : Submodule A A, IsSimpleModule A I → ∃ j : κ, Nonempty (I ≃ₗ[A] V j))
    (j : κ) :
    (hτ.centralCharElemBasis b hVj hnoniso hexh j : A) = hτ.centralCharElem b (V j) := by
  simp [centralCharElemBasis]

/-- **Split semisimple symmetric algebra decomposition**: over a semisimple Schur-split symmetric
$K$-algebra $(A, \tau)$ (`[Algebra.IsSchurSplit K A]`), there exists a finite pairwise
non-isomorphic family of simple left ideals $S_1, \dots, S_n$ of $A$ exhausting all simple left
$A$-modules up to isomorphism such that the Geck–Pfeiffer primitive central idempotents
`hτ.primitiveCentralIdempotent b (Algebra.IsSchurSplit.isSchurSplit (S i))` form a complete system
of orthogonal block idempotents of $A$ and $\{z_{S_i}\}$ is a $K$-basis of $Z_K(A)$. -/
theorem exists_completeOrthogonalIdempotents_of_isSchurSplit [Algebra.IsSchurSplit K A]
    (b : Module.Basis ι K A) :
    ∃ (n : ℕ) (S : Fin n → Submodule A A) (hS : ∀ i, IsSimpleModule A (S i)),
      let hSplit : ∀ i, Module.IsSchurSplit K A (S i) := fun i ↦ by
        have := hS i
        have : IsScalarTower K A (S i) := Submodule.isScalarTower (S i)
        exact Algebra.IsSchurSplit.isSchurSplit (k := K) (A := A) (S i)
      (Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j)) ∧
      (∀ (M : Type v) [AddCommGroup M] [Module A M] [IsSimpleModule A M],
        ∃ i, Nonempty (M ≃ₗ[A] S i)) ∧
      CompleteOrthogonalIdempotents (fun i ↦ hτ.primitiveCentralIdempotent b (hSplit i)) ∧
      {x : A | Ring.IsBlockIdempotent x} =
        Set.range (fun i ↦ hτ.primitiveCentralIdempotent b (hSplit i)) ∧
      Nonempty (Module.Basis (Fin n) K (Subalgebra.center K A)) := by
  obtain ⟨P⟩ := (IsSemisimpleRing.isSchurSplit_iff_nonempty_splitWedderburnAlgebraPresentation
    K A).mp inferInstance
  have : ∀ i, IsSimpleRing (Matrix (Fin (P.degree i)) (Fin (P.degree i)) K) :=
    fun _ ↦ inferInstance
  obtain ⟨S, hS, hinj, hexh_ideal⟩ := P.equiv.toRingEquiv.exists_simpleSubmodule_of_pi
  have hnoniso : Pairwise fun i j ↦ IsEmpty (S i ≃ₗ[A] S j) :=
    fun i j hij ↦ ⟨fun f ↦ hij (hinj i j ⟨f⟩)⟩
  have : ∀ i, IsSimpleModule A (S i) := hS
  have : ∀ i, IsScalarTower K A (S i) := fun i ↦ Submodule.isScalarTower (S i)
  let hSplit : ∀ i, Module.IsSchurSplit K A (S i) := fun i ↦
    Algebra.IsSchurSplit.isSchurSplit (k := K) (A := A) (S i)
  refine ⟨P.blockCount, S, hS, hnoniso,
    fun M _ _ _ ↦ TauCeti.exists_nonempty_linearEquiv_of_forall_submodule hexh_ideal M,
    hτ.completeOrthogonalIdempotents_primitiveCentralIdempotent b hSplit hnoniso hexh_ideal,
    hτ.setOf_isBlockIdempotent_eq_range_primitiveCentralIdempotent b hSplit hnoniso hexh_ideal,
    ⟨hτ.centralCharElemBasis b hSplit hnoniso hexh_ideal⟩⟩

end Semisimple

end SemisimpleIdempotents

end LinearMap.IsSymmetrizingTrace

/-! ### 4. Nontrivial positive semisimple and modular non-projective witnesses over $\mathbb{Q}$ -/

namespace Matrix

/-- Positive semisimple witness on $M_2(\mathbb{Q})$ with `Matrix.traceLinearMap`: the natural
$2$-dimensional Schur-split representation $\mathbb{Q}^2$ has `schurElem = 1` and
`primitiveCentralIdempotent = 1`. -/
theorem schurElem_and_primitiveCentralIdempotent_fin_two_rat :
    let hτ := isSymmetrizingTrace_traceLinearMap_fin_two_rat
    let b := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
    Nontrivial (Matrix (Fin 2) (Fin 2) ℚ) ∧
      hτ.schurElem b Matrix.isSchurSplit_fin_two_rat = 1 ∧
      hτ.primitiveCentralIdempotent b Matrix.isSchurSplit_fin_two_rat = 1 := by
  let hτ := isSymmetrizingTrace_traceLinearMap_fin_two_rat
  let b := Matrix.stdBasis ℚ (Fin 2) (Fin 2)
  have hrep : Algebra.repTrace ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Fin 2 → ℚ) =
      Matrix.traceLinearMap (Fin 2) ℚ ℚ := LinearMap.ext fun X ↦ by
    rw [Algebra.repTrace_apply, LinearMap.trace_eq_matrix_trace ℚ (Pi.basisFun ℚ (Fin 2)),
      Matrix.traceLinearMap_apply]; congr 1; ext i j
    rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, Pi.basisFun_apply, Algebra.lsmul_apply,
      Matrix.smul_eq_mulVec, Matrix.mulVec_single, MulOpposite.op_one, one_smul, Matrix.col_apply]
  have hz : hτ.centralCharElem b (Fin 2 → ℚ) = 1 :=
    hτ.eq_of_forall_apply_mul_eq_left fun X ↦ by rw [hτ.apply_centralCharElem_mul, hrep, one_mul]
  have hschur : hτ.schurElem b Matrix.isSchurSplit_fin_two_rat = 1 :=
    Matrix.isSchurSplit_fin_two_rat.centralCharacter_eq_of_smul_eq fun v ↦ by
      change hτ.centralCharElem b (Fin 2 → ℚ) • v = (1 : ℚ) • v; rw [hz, one_smul, one_smul]
  refine ⟨inferInstance, hschur, ?_⟩
  rw [LinearMap.IsSymmetrizingTrace.primitiveCentralIdempotent_def, hschur, inv_one, hz, one_smul]

end Matrix

namespace DualNumber

/-- Over $\mathbb{Q}$, the residue module $\mathbb{Q} = \mathbb{Q}[\varepsilon] / (\varepsilon)$
(`Algebra.TwistModule (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ℚ`) is Schur-split over $\mathbb{Q}$, yet is
**not** projective over `DualNumber ℚ` and has vanishing Schur element `schurElem = 0`. -/
theorem not_projective_and_schurElem_eq_zero_rat :
    let hτ := isSymmetrizingTrace_sndHom ℚ
    let b := TauCeti.dualNumberBasis ℚ
    let V := Algebra.TwistModule (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ℚ
    Nontrivial (DualNumber ℚ) ∧
      ∃ hV : Module.IsSchurSplit ℚ (DualNumber ℚ) V,
        hτ.schurElem b hV = 0 ∧ ¬ Module.Projective (DualNumber ℚ) V := by
  let hτ := isSymmetrizingTrace_sndHom ℚ; let b := TauCeti.dualNumberBasis ℚ
  let V := Algebra.TwistModule (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ℚ
  have hV : Module.IsSchurSplit ℚ (DualNumber ℚ) V :=
    (Algebra.TwistModule.isSchurSplit_iff_of_surjective fun r ↦ ⟨TrivSqZeroExt.inl r, rfl⟩).mpr
      (Module.IsSchurSplit.self ℚ)
  have heps : TrivSqZeroExt.fstHom ℚ ℚ ℚ DualNumber.eps = 0 := DualNumber.fst_eps
  have hz : hτ.centralCharElem b V = DualNumber.eps := by
    rw [LinearMap.IsSymmetrizingTrace.centralCharElem_def, Fin.sum_univ_two,
      TauCeti.dualNumberBasis_zero, TauCeti.dualNumberBasis_one, dualBasis_dualNumberBasis,
      ite_eq_left rfl, Algebra.repTrace_twistModule_apply, Algebra.repTrace_twistModule_apply,
      map_one, Algebra.repTrace_one, Module.finrank_self, Nat.cast_one, one_smul, heps,
      map_zero, zero_smul, add_zero]
  have hschur : hτ.schurElem b hV = 0 :=
    hV.centralCharacter_eq_of_ne_zero_of_smul_eq
      (v₀ := Algebra.TwistModule.of (TrivSqZeroExt.fstHom ℚ ℚ ℚ) ℚ 1)
      ((Algebra.TwistModule.of _ ℚ).map_ne_zero_iff.mpr one_ne_zero) <| by
        change hτ.centralCharElem b V • Algebra.TwistModule.of _ ℚ 1 = 0 • _
        rw [hz, Algebra.TwistModule.smul_of, zero_smul, heps, zero_smul, map_zero]
  exact ⟨inferInstance, hV, hschur,
    fun hp ↦ (hτ.schurElem_ne_zero_iff_projective b hV).mpr hp hschur⟩

end DualNumber

end
