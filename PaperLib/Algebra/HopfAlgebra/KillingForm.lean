module

public import PaperLib.Algebra.Bialgebra.SweedlerFour
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Bialgebra.Equiv
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# The Hopf Adjoint Representation, Killing Form, and Killing Radical

Over a commutative semiring $R$ and an $R$-Hopf algebra $H$ with antipode $S$, this module
constructs the left adjoint representation, the Hopf Killing bilinear form, its radical ideal,
the group-algebra centralizer trace formula, and non-degeneracy/degeneracy witnesses:

1. **Left adjoint representation (`HopfAlgebra.adjointRep`)**: the $R$-algebra homomorphism
   $\mathrm{ad} \colon H \to \mathrm{End}_R(H)$ sending
   $a \mapsto (b \mapsto \sum a_{(1)}\,b\,S(a_{(2)}))$, constructed via `TensorProduct.lift` of
   `(x, y) ↦ LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (antipode R y)` composed with
   `Coalgebra.comul`, with Sweedler expansion, unit/multiplication laws, bialgebra-equivalence
   conjugation invariance `BialgEquiv.adjointRep_conj`, and group-algebra formula
   `MonoidAlgebra.adjointRep_single_apply`.
2. **Hopf Killing form (`HopfAlgebra.killingForm`)**: over a commutative ring $R$, the symmetric
   associative $R$-bilinear form $\kappa(a, b) = \mathrm{tr}(\mathrm{ad}(ab))$, together with
   symmetry `killingForm_symm`, associativity `killingForm_mul_assoc`, and bialgebra-isomorphism
   invariance `killingForm_congr`.
3. **Killing radical (`HopfAlgebra.killingRadical`, `HopfAlgebra.killingRadicalTwoSidedIdeal`)**:
   the orthogonal radical $H^\perp = \{a \in H \mid \forall b \in H,\; \kappa(a, b) = 0\}$ as both
   an $R$-submodule and a two-sided ideal of $H$, together with bialgebra-isomorphism transport and
   `finrank` invariance.
4. **Group-algebra centralizer formula**: for any finite group $G$ and commutative ring $R$,
   $\mathrm{tr}(\mathrm{ad}(r g)) = |C_G(g)|\,r$ (`MonoidAlgebra.trace_adjointRep_single`) and
   $\kappa(r g, s h) = |C_G(gh)|\,rs$ (`MonoidAlgebra.killingForm_single`).
5. **Nontrivial witnesses**: non-degeneracy (`killingRadical = ⊥`) on the non-abelian group
   algebra $\mathbb{Q}[D_3]$ (`MonoidAlgebra ℚ (DihedralGroup 3)`) and degeneracy
   (`killingRadical ≠ ⊥`) on Sweedler's four-dimensional Hopf algebra
   `HopfAlgebra.SweedlerFour ℚ`.

## Main declarations

- `HopfAlgebra.adjointRep`, `HopfAlgebra.adjointRep_def`, `HopfAlgebra.adjointRep_apply_sum`,
  `HopfAlgebra.adjointRep_one`, `HopfAlgebra.adjointRep_mul`, `BialgEquiv.adjointRep_conj`,
  `MonoidAlgebra.adjointRep_single_apply`, `MonoidAlgebra.adjointRep_single_single`.
- `HopfAlgebra.killingForm`, `HopfAlgebra.killingForm_apply`, `HopfAlgebra.killingForm_symm`,
  `HopfAlgebra.killingForm_mul_assoc`, `HopfAlgebra.killingForm_congr`,
  `HopfAlgebra.killingForm_isSymm`.
- `HopfAlgebra.killingRadical`, `HopfAlgebra.killingRadicalTwoSidedIdeal`,
  `HopfAlgebra.mem_killingRadical_iff`, `HopfAlgebra.mem_killingRadical_iff_right`,
  `HopfAlgebra.mem_killingRadicalTwoSidedIdeal_iff`, `HopfAlgebra.mul_mem_killingRadical_left`,
  `HopfAlgebra.mul_mem_killingRadical_right`, `BialgEquiv.map_killingRadical`,
  `BialgEquiv.killingRadicalEquiv`, `BialgEquiv.finrank_killingRadical_eq`.
- `MonoidAlgebra.trace_adjointRep_single`, `MonoidAlgebra.trace_adjointRep_single_eq_natCard`,
  `MonoidAlgebra.killingForm_single`, `MonoidAlgebra.killingForm_single_eq_natCard`.
- `HopfAlgebra.killingRadical_monoidAlgebra_dihedralThree_eq_bot`,
  `HopfAlgebra.SweedlerFour.x_mem_killingRadical`,
  `HopfAlgebra.SweedlerFour.one_notMem_killingRadical_rat`,
  `HopfAlgebra.SweedlerFour.killingRadical_ne_bot`.

## Formalization notes

None.

## References

* Zhihua Wang, Gongxiang Liu, Libin Li, *Invariants from the Sweedler power maps on integrals*,
  arXiv:2201.10710 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Coalgebra TensorProduct

namespace HopfAlgebra

/-! ### 1. The Left Adjoint Representation -/

section AdjointRep

variable {R H : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H]

variable (R H) in
private noncomputable def adjointRepBilin : H →ₗ[R] H →ₗ[R] Module.End R H :=
  LinearMap.mk₂ R
    (fun x y : H ↦ LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (antipode R y))
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_mul_assoc _ _ _)
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add])
    (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)

variable (R H) in
private noncomputable def adjointRepTensor : H ⊗[R] H →ₗ[R] Module.End R H :=
  TensorProduct.lift (adjointRepBilin R H)

private lemma adjointRepTensor_tmul (x y b : H) :
    adjointRepTensor R H (x ⊗ₜ[R] y) b = x * (b * antipode R y) := rfl

private lemma adjointRepTensor_one :
    adjointRepTensor R H ((1 : H) ⊗ₜ[R] (1 : H)) = 1 := by
  ext b
  simp [adjointRepTensor_tmul]

private lemma adjointRepTensor_mul (z w : H ⊗[R] H) :
    adjointRepTensor R H (z * w) = adjointRepTensor R H z * adjointRepTensor R H w := by
  induction z using TensorProduct.inductionOn with
  | add z₁ z₂ hz₁ hz₂ => simp only [add_mul, map_add, hz₁, hz₂]
  | tmul x₁ x₂ =>
    induction w using TensorProduct.inductionOn with
    | add w₁ w₂ hw₁ hw₂ => simp only [mul_add, map_add, hw₁, hw₂]
    | tmul y₁ y₂ =>
      ext b
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_apply_eq_comp,
        adjointRepTensor_tmul, antipode_mul_antidistrib, mul_assoc]

variable (R H) in
/-- Left adjoint representation $\mathrm{ad} \colon H \to_R \mathrm{End}_R(H)$ of an $R$-Hopf
algebra $H$, sending $a \mapsto (b \mapsto \sum a_{(1)}\,b\,S(a_{(2)}))$ via `TensorProduct.lift`
of `fun x y ↦ LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (antipode R y)` composed with
`Coalgebra.comul`. -/
noncomputable def adjointRep : H →ₐ[R] Module.End R H :=
  AlgHom.ofLinearMap
    (TensorProduct.lift
      (LinearMap.mk₂ R
        (fun x y : H ↦ LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (antipode R y))
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _)
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_mul_assoc _ _ _)
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add])
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp)) ∘ₗ
      Coalgebra.comul)
    (by
      rw [LinearMap.comp_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def]
      exact adjointRepTensor_one)
    (fun a a' ↦ by
      rw [LinearMap.comp_apply, Bialgebra.comul_mul]
      exact adjointRepTensor_mul _ _)

/-- Definitional characterization of `HopfAlgebra.adjointRep` as `TensorProduct.lift` of
`fun x y ↦ LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (antipode R y)` composed with
`Coalgebra.comul`. -/
theorem adjointRep_def (a : H) :
    adjointRep R H a =
      TensorProduct.lift
        (LinearMap.mk₂ R
          (fun x y : H ↦ LinearMap.mulLeft R x ∘ₗ LinearMap.mulRight R (antipode R y))
          (fun _ _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _)
          (fun _ _ _ ↦ LinearMap.ext fun _ ↦ smul_mul_assoc _ _ _)
          (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp [mul_add])
          (fun _ _ _ ↦ LinearMap.ext fun _ ↦ by simp))
        (Coalgebra.comul a) := rfl

/-- Sweedler sum expansion of `HopfAlgebra.adjointRep R H a b` along any coproduct representation
`r : Coalgebra.Repr R a ι`: $\mathrm{ad}(a)(b) = \sum_i a_{1,i}\,b\,S(a_{2,i})$. -/
theorem adjointRep_apply_sum {a : H} {ι : Type*} (r : Coalgebra.Repr R a ι) (b : H) :
    adjointRep R H a b = ∑ i ∈ r.index, r.left i * b * antipode R (r.right i) := by
  rw [adjointRep_def, ← r.eq, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_assoc]

/-- The left adjoint action of `1 : H` is the identity endomorphism. -/
@[simp]
theorem adjointRep_one : adjointRep R H 1 = 1 := map_one (adjointRep R H)

/-- Multiplicativity of the left adjoint representation:
$\mathrm{ad}(a b) = \mathrm{ad}(a)\,\mathrm{ad}(b)$. -/
theorem adjointRep_mul (a b : H) :
    adjointRep R H (a * b) = adjointRep R H a * adjointRep R H b :=
  map_mul (adjointRep R H) a b

end AdjointRep

/-! ### 2. The Hopf Killing Form -/

section KillingForm

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

variable (R H) in
/-- The **Hopf Killing form** $\kappa \colon H \times H \to R$ on an $R$-Hopf algebra $H$, defined
by $\kappa(a, b) = \mathrm{tr}(\mathrm{ad}(ab))$. -/
noncomputable def killingForm : LinearMap.BilinForm R H :=
  ((LinearMap.mul R H).compr₂ (adjointRep R H).toLinearMap).compr₂ (LinearMap.trace R H)

/-- Pointwise evaluation formula for `HopfAlgebra.killingForm`:
$\kappa(a, b) = \mathrm{tr}(\mathrm{ad}(ab))$. -/
@[simp, grind =]
theorem killingForm_apply (a b : H) :
    killingForm R H a b = LinearMap.trace R H (adjointRep R H (a * b)) := rfl

/-- Symmetry of the Hopf Killing form: $\kappa(a, b) = \kappa(b, a)$. -/
theorem killingForm_symm (a b : H) : killingForm R H a b = killingForm R H b a := by
  rw [killingForm_apply, killingForm_apply, adjointRep_mul, adjointRep_mul,
    LinearMap.trace_mul_comm]

/-- Associativity of the Hopf Killing form: $\kappa(ab, c) = \kappa(a, bc)$. -/
theorem killingForm_mul_assoc (a b c : H) :
    killingForm R H (a * b) c = killingForm R H a (b * c) := by
  rw [killingForm_apply, killingForm_apply, mul_assoc]

/-- Predicate form of symmetry for `HopfAlgebra.killingForm`. -/
theorem killingForm_isSymm : (killingForm R H).IsSymm := ⟨killingForm_symm⟩

end KillingForm

/-! ### 3. The Killing Radical as a Submodule and Two-Sided Ideal -/

section KillingRadical

variable {R H : Type*} [CommRing R] [Ring H] [HopfAlgebra R H]

variable (R H) in
/-- The **Killing radical** $H^\perp = \{a \in H \mid \forall b \in H,\; \kappa(a, b) = 0\}$ as an
$R$-submodule of $H$. -/
noncomputable def killingRadical : Submodule R H where
  carrier := {a | ∀ b, killingForm R H a b = 0}
  zero_mem' b := by simp
  add_mem' ha hb b := by simp [ha b, hb b]
  smul_mem' r a ha b := by simp [ha b]

/-- Membership characterization for `HopfAlgebra.killingRadical`:
$a \in H^\perp \iff \forall b \in H,\; \kappa(a, b) = 0$. -/
@[simp, grind =]
theorem mem_killingRadical_iff {a : H} :
    a ∈ killingRadical R H ↔ ∀ b : H, killingForm R H a b = 0 := Iff.rfl

/-- Right-argument membership characterization for `HopfAlgebra.killingRadical`:
$a \in H^\perp \iff \forall b \in H,\; \kappa(b, a) = 0$. -/
theorem mem_killingRadical_iff_right {a : H} :
    a ∈ killingRadical R H ↔ ∀ b : H, killingForm R H b a = 0 := by
  simp only [mem_killingRadical_iff, killingForm_symm]

/-- Left multiplication absorbs into `HopfAlgebra.killingRadical`. -/
theorem mul_mem_killingRadical_left {a : H} (ha : a ∈ killingRadical R H) (x : H) :
    x * a ∈ killingRadical R H := by
  rw [mem_killingRadical_iff] at ha ⊢
  intro b
  rw [killingForm_mul_assoc, killingForm_symm, killingForm_mul_assoc, ha]

/-- Right multiplication absorbs into `HopfAlgebra.killingRadical`. -/
theorem mul_mem_killingRadical_right {a : H} (ha : a ∈ killingRadical R H) (x : H) :
    a * x ∈ killingRadical R H := by
  rw [mem_killingRadical_iff] at ha ⊢
  intro b
  rw [killingForm_mul_assoc, ha]

variable (R H) in
/-- The **Killing radical** $H^\perp$ packaged as a two-sided ideal of $H$ with the same
underlying carrier as `HopfAlgebra.killingRadical R H`. -/
noncomputable def killingRadicalTwoSidedIdeal : TwoSidedIdeal H :=
  TwoSidedIdeal.mk' (killingRadical R H : Set H)
    (killingRadical R H).zero_mem
    (fun ha hb ↦ (killingRadical R H).add_mem ha hb)
    (fun ha ↦ (killingRadical R H).neg_mem ha)
    (fun {x _} ha ↦ mul_mem_killingRadical_left ha x)
    (fun {_ y} ha ↦ mul_mem_killingRadical_right ha y)

/-- Membership in `HopfAlgebra.killingRadicalTwoSidedIdeal R H` coincides with membership in
`HopfAlgebra.killingRadical R H`. -/
@[simp, grind =]
theorem mem_killingRadicalTwoSidedIdeal_iff {a : H} :
    a ∈ killingRadicalTwoSidedIdeal R H ↔ a ∈ killingRadical R H :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ a

end KillingRadical

end HopfAlgebra

/-! ### 4. Bialgebra Isomorphism Invariance -/

namespace BialgEquiv

open HopfAlgebra

/-- Any $R$-bialgebra isomorphism $e \colon H \simeq_{\mathrm{bialg}} K$ conjugates the left
adjoint representation: $\mathrm{ad}_K(e(a)) = e \circ \mathrm{ad}_H(a) \circ e^{-1}$. -/
theorem adjointRep_conj {R H K : Type*} [CommSemiring R] [Semiring H] [Semiring K]
    [HopfAlgebra R H] [HopfAlgebra R K] (e : H ≃ₐc[R] K) (a : H) :
    adjointRep R K (e a) = e.toAlgEquiv.toLinearEquiv.conj (adjointRep R H a) := by
  classical
  ext y
  obtain ⟨b, rfl⟩ := EquivLike.surjective e y
  have hsymm : e.toAlgEquiv.toLinearEquiv.symm (e b) = b := e.symm_apply_apply b
  rw [LinearEquiv.conj_apply_apply, hsymm]
  change adjointRep R K (e a) (e b) = e (adjointRep R H a b)
  let ra := ℛ R a
  let rea : Coalgebra.Repr R (e a) _ :=
    ⟨ra.index, fun i ↦ e (ra.left i), fun i ↦ e (ra.right i), by
      rw [← CoalgHomClass.map_comp_comul_apply (R := R) e a, ← ra.eq, map_sum]
      rfl⟩
  rw [adjointRep_apply_sum rea, adjointRep_apply_sum ra, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [rea]

end BialgEquiv

namespace HopfAlgebra

/-- Bialgebra-isomorphism invariance of the Hopf Killing form:
$\kappa_K(e(a), e(b)) = \kappa_H(a, b)$. -/
theorem killingForm_congr {R H K : Type*} [CommRing R] [Ring H] [Ring K]
    [HopfAlgebra R H] [HopfAlgebra R K] (e : H ≃ₐc[R] K) (a b : H) :
    killingForm R K (e a) (e b) = killingForm R H a b := by
  rw [killingForm_apply, killingForm_apply, ← map_mul, e.adjointRep_conj, LinearMap.trace_conj']

end HopfAlgebra

namespace BialgEquiv

open HopfAlgebra

section KillingRadicalEquiv

variable {R H K : Type*} [CommRing R] [Ring H] [Ring K] [HopfAlgebra R H] [HopfAlgebra R K]

/-- A bialgebra isomorphism preserves and reflects membership in `HopfAlgebra.killingRadical`. -/
theorem apply_mem_killingRadical_iff (e : H ≃ₐc[R] K) {a : H} :
    e a ∈ killingRadical R K ↔ a ∈ killingRadical R H := by
  simp only [mem_killingRadical_iff]
  refine ⟨fun h b ↦ ?_, fun h b' ↦ ?_⟩
  · simpa [killingForm_congr e a b] using h (e b)
  · rw [← e.apply_symm_apply b', killingForm_congr]
    exact h (e.symm b')

/-- Any $R$-bialgebra isomorphism $e \colon H \simeq_{\mathrm{bialg}} K$ maps `killingRadical R H`
onto `killingRadical R K`. -/
@[simp, grind =]
theorem map_killingRadical (e : H ≃ₐc[R] K) :
    (killingRadical R H).map (e.toAlgEquiv.toLinearEquiv : H →ₗ[R] K) = killingRadical R K := by
  ext y
  rw [Submodule.mem_map_equiv]
  exact e.symm.apply_mem_killingRadical_iff

/-- Restrict an $R$-bialgebra isomorphism $e \colon H \simeq_{\mathrm{bialg}} K$ to an $R$-linear
isomorphism between their Killing radicals. -/
noncomputable def killingRadicalEquiv (e : H ≃ₐc[R] K) :
    killingRadical R H ≃ₗ[R] killingRadical R K :=
  e.toAlgEquiv.toLinearEquiv.ofSubmodules (killingRadical R H) (killingRadical R K)
    e.map_killingRadical

/-- Underlying carrier evaluation of `BialgEquiv.killingRadicalEquiv`. -/
@[simp]
theorem killingRadicalEquiv_apply (e : H ≃ₐc[R] K) (a : killingRadical R H) :
    (e.killingRadicalEquiv a : K) = e (a : H) := rfl

/-- Underlying carrier inverse evaluation of `BialgEquiv.killingRadicalEquiv`. -/
@[simp]
theorem killingRadicalEquiv_symm_apply (e : H ≃ₐc[R] K) (b : killingRadical R K) :
    (e.killingRadicalEquiv.symm b : H) = e.symm (b : K) := by
  rw [killingRadicalEquiv, LinearEquiv.ofSubmodules_symm_apply]
  rfl

/-- Isomorphic Hopf algebras have Killing radicals of the same `Module.finrank`. -/
theorem finrank_killingRadical_eq (e : H ≃ₐc[R] K) :
    Module.finrank R (killingRadical R H) = Module.finrank R (killingRadical R K) :=
  e.killingRadicalEquiv.finrank_eq

end KillingRadicalEquiv

end BialgEquiv

/-! ### 5. Group-Algebra Adjoint Action and Centralizer Killing Formula -/

namespace MonoidAlgebra

open HopfAlgebra

section AdjointSingle

variable {R G : Type*} [CommSemiring R] [Group G]

/-- In a group algebra `MonoidAlgebra R G`, the left adjoint action of `single g r` on `b` is
conjugation scaled by `r`: $\mathrm{ad}(r g)(b) = (r g)\,b\,g^{-1}$. -/
@[simp, grind =]
theorem adjointRep_single_apply (g : G) (r : R) (b : MonoidAlgebra R G) :
    adjointRep R (MonoidAlgebra R G) (single g r) b = single g r * b * single g⁻¹ 1 := by
  have hsingle : single g r = r • single g (1 : R) := by
    rw [smul_single, smul_eq_mul, mul_one]
  rw [hsingle, map_smul, LinearMap.smul_apply]
  let rep : Coalgebra.Repr R (single g (1 : R) : MonoidAlgebra R G) Unit :=
    ⟨Finset.univ, fun _ ↦ single g 1, fun _ ↦ single g 1, by
      rw [Finset.univ_unique, Finset.sum_singleton]
      exact (isGroupLikeElem_single_one (R := R) (A := R) g).comul_eq_tmul_self.symm⟩
  rw [adjointRep_apply_sum rep b]
  simp only [rep, Finset.univ_unique, Finset.sum_singleton, antipode_single,
    CommSemiring.antipode_eq_id, LinearMap.id_apply]
  rw [← smul_mul_assoc, ← smul_mul_assoc, smul_single, smul_eq_mul, mul_one]

/-- Conjugation formula on basis monomials in a group algebra:
$\mathrm{ad}(r g)(s x) = (rs)\,g x g^{-1}$. -/
theorem adjointRep_single_single (g x : G) (r s : R) :
    adjointRep R (MonoidAlgebra R G) (single g r) (single x s) = single (g * x * g⁻¹) (r * s) := by
  rw [adjointRep_single_apply, single_mul_single, single_mul_single, mul_one]

end AdjointSingle

section GroupKillingFormula

variable {R G : Type*} [CommRing R] [Group G] [Fintype G]

/-- In a finite group algebra `MonoidAlgebra R G`, the trace of $\mathrm{ad}(r g)$ equals
$|C_G(g)| \cdot r$. -/
theorem trace_adjointRep_single [DecidableEq G] (g : G) (r : R) :
    LinearMap.trace R (MonoidAlgebra R G)
        (adjointRep R (MonoidAlgebra R G) (single g r)) =
      ((Finset.univ.filter (fun x : G ↦ g * x = x * g)).card : R) * r := by
  rw [LinearMap.trace_eq_matrix_trace R (MonoidAlgebra.basis G R), Matrix.trace]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, MonoidAlgebra.basis_apply,
    adjointRep_single_single, mul_one]
  have hdiag : ∀ x : G,
      (MonoidAlgebra.basis G R).repr (single (g * x * g⁻¹) r) x =
        if g * x = x * g then r else 0 := fun x ↦ by
    change (single (g * x * g⁻¹) r).coeff x = _
    rw [coeff_single, Finsupp.single_apply]
    simp only [eq_comm (a := x), mul_inv_eq_iff_eq_mul]
  simp_rw [hdiag, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul]

/-- **Group-algebra Killing form formula**: for a finite group $G$ and $g, h \in G$, $r, s \in R$,
$\kappa(r g, s h) = |C_G(gh)|\,rs$. -/
theorem killingForm_single [DecidableEq G] (g h : G) (r s : R) :
    killingForm R (MonoidAlgebra R G) (single g r) (single h s) =
      ((Finset.univ.filter (fun x : G ↦ (g * h) * x = x * (g * h))).card : R) * (r * s) := by
  rw [killingForm_apply, single_mul_single, trace_adjointRep_single]

end GroupKillingFormula

section GroupKillingFormulaNatCard

variable {R G : Type*} [CommRing R] [Group G] [Finite G]

/-- `Nat.card (Subgroup.centralizer ({g} : Set G))` variant of
`MonoidAlgebra.trace_adjointRep_single`, requiring no `[DecidableEq G]` instance. -/
theorem trace_adjointRep_single_eq_natCard (g : G) (r : R) :
    LinearMap.trace R (MonoidAlgebra R G)
        (adjointRep R (MonoidAlgebra R G) (single g r)) =
      (Nat.card (Subgroup.centralizer ({g} : Set G)) : R) * r := by
  classical
  cases nonempty_fintype G
  rw [trace_adjointRep_single]
  have hcard : Nat.card (Subgroup.centralizer ({g} : Set G)) =
      (Finset.univ.filter (fun x : G ↦ g * x = x * g)).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext x
    simp [Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]
  rw [hcard]

/-- `Nat.card (Subgroup.centralizer ({g * h} : Set G))` variant of
`MonoidAlgebra.killingForm_single`, requiring no `[DecidableEq G]` instance. -/
theorem killingForm_single_eq_natCard (g h : G) (r s : R) :
    killingForm R (MonoidAlgebra R G) (single g r) (single h s) =
      (Nat.card (Subgroup.centralizer ({g * h} : Set G)) : R) * (r * s) := by
  rw [killingForm_apply, single_mul_single, trace_adjointRep_single_eq_natCard]

end GroupKillingFormulaNatCard

end MonoidAlgebra

/-! ### 6. Nontrivial Non-Degeneracy and Degeneracy Witnesses -/

namespace HopfAlgebra

section DihedralWitness

private def dihedralThreeCentralizerCard : DihedralGroup 3 → ℕ
  | .r 0 => 6
  | .r 1 => 3
  | .r 2 => 3
  | .sr 0 => 2
  | .sr 1 => 2
  | .sr 2 => 2

private lemma card_filter_dihedralThree (k : DihedralGroup 3) :
    (Finset.univ.filter (fun x : DihedralGroup 3 ↦ k * x = x * k)).card =
      dihedralThreeCentralizerCard k := by
  rcases k with i | i <;> fin_cases i <;> decide

private lemma killingForm_monoidAlgebra_dihedralThree_single_one (g h : DihedralGroup 3) :
    killingForm ℚ (MonoidAlgebra ℚ (DihedralGroup 3))
        (MonoidAlgebra.single g 1) (MonoidAlgebra.single h 1) =
      (dihedralThreeCentralizerCard (g * h) : ℚ) := by
  rw [MonoidAlgebra.killingForm_single, mul_one, mul_one, card_filter_dihedralThree]

private lemma monoidAlgebra_decomp_dihedralThree (a : MonoidAlgebra ℚ (DihedralGroup 3)) :
    a = ∑ g : DihedralGroup 3, a.coeff g • MonoidAlgebra.single g (1 : ℚ) := by
  conv_lhs => rw [← a.sum_coeff_single]
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ MonoidAlgebra.single_zero _)]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]

private lemma killingForm_dihedralThree_eval (a : MonoidAlgebra ℚ (DihedralGroup 3))
    (h : DihedralGroup 3) :
    killingForm ℚ (MonoidAlgebra ℚ (DihedralGroup 3)) a (MonoidAlgebra.single h 1) =
      ∑ g : DihedralGroup 3, a.coeff g * (dihedralThreeCentralizerCard (g * h) : ℚ) := by
  conv_lhs => rw [monoidAlgebra_decomp_dihedralThree a]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    killingForm_monoidAlgebra_dihedralThree_single_one]

private lemma sum_zmod_three (g : ZMod 3 → ℚ) :
    (∑ i : ZMod 3, g i) = g 0 + g 1 + g 2 := by
  have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
  have h0 : (0 : ZMod 3) ∉ ({1, 2} : Finset (ZMod 3)) := by decide
  have h1 : (1 : ZMod 3) ∉ ({2} : Finset (ZMod 3)) := by decide
  rw [huniv, Finset.sum_insert h0, Finset.sum_insert h1, Finset.sum_singleton, add_assoc]

private lemma sum_dihedralThree_eq (f : DihedralGroup 3 → ℚ) :
    (∑ g : DihedralGroup 3, f g) =
      f (.r 0) + f (.r 1) + f (.r 2) + f (.sr 0) + f (.sr 1) + f (.sr 2) := by
  rw [Fintype.sum_equiv (DihedralGroup.equivSum (n := 3)) f
    (Sum.elim (fun i : ZMod 3 ↦ f (.r i)) (fun i : ZMod 3 ↦ f (.sr i)))
    (by rintro (i | i) <;> rfl)]
  rw [Fintype.sum_sum_type]
  dsimp only [Sum.elim]
  rw [sum_zmod_three, sum_zmod_three]
  ring

/-- Non-degeneracy witness: the Killing radical of $\mathbb{Q}[D_3]$ (`MonoidAlgebra ℚ
(DihedralGroup 3)`) is trivial (`⊥`). -/
theorem killingRadical_monoidAlgebra_dihedralThree_eq_bot :
    killingRadical ℚ (MonoidAlgebra ℚ (DihedralGroup 3)) = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  rw [Submodule.mem_bot]
  rw [mem_killingRadical_iff] at ha
  have heq (h : DihedralGroup 3) :
      ∑ g : DihedralGroup 3, a.coeff g * (dihedralThreeCentralizerCard (g * h) : ℚ) = 0 := by
    rw [← killingForm_dihedralThree_eval a h]
    exact ha (MonoidAlgebra.single h 1)
  have hr0 := heq (.r 0)
  have hr1 := heq (.r 1)
  have hr2 := heq (.r 2)
  have hs0 := heq (.sr 0)
  have hs1 := heq (.sr 1)
  have hs2 := heq (.sr 2)
  simp only [sum_dihedralThree_eq, DihedralGroup.r_mul_r, DihedralGroup.sr_mul_r,
    DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_sr] at hr0 hr1 hr2 hs0 hs1 hs2
  have hmod1 : (0 : ZMod 3) + 0 = 0 ∧ (1 : ZMod 3) + 0 = 1 ∧ (2 : ZMod 3) + 0 = 2 ∧
      (0 : ZMod 3) + 1 = 1 ∧ (1 : ZMod 3) + 1 = 2 ∧ (2 : ZMod 3) + 1 = 0 ∧
      (0 : ZMod 3) + 2 = 2 ∧ (1 : ZMod 3) + 2 = 0 ∧ (2 : ZMod 3) + 2 = 1 := by decide
  have hmod2 : (0 : ZMod 3) - 0 = 0 ∧ (0 : ZMod 3) - 1 = 2 ∧ (0 : ZMod 3) - 2 = 1 ∧
      (1 : ZMod 3) - 0 = 1 ∧ (1 : ZMod 3) - 1 = 0 ∧ (1 : ZMod 3) - 2 = 2 ∧
      (2 : ZMod 3) - 0 = 2 ∧ (2 : ZMod 3) - 1 = 1 ∧ (2 : ZMod 3) - 2 = 0 := by decide
  simp only [hmod1, hmod2, dihedralThreeCentralizerCard,
    Nat.cast_ofNat] at hr0 hr1 hr2 hs0 hs1 hs2
  have hc0 : a.coeff (.r 0) = 0 ∧ a.coeff (.r 1) = 0 ∧ a.coeff (.r 2) = 0 ∧
      a.coeff (.sr 0) = 0 ∧ a.coeff (.sr 1) = 0 ∧ a.coeff (.sr 2) = 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  rw [monoidAlgebra_decomp_dihedralThree a]
  refine Finset.sum_eq_zero fun g _ ↦ ?_
  have hg : a.coeff g = 0 := by
    have huniv : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rcases g with i | i <;>
    · have hi : i ∈ ({0, 1, 2} : Finset (ZMod 3)) := huniv ▸ Finset.mem_univ i
      rcases Finset.mem_insert.mp hi with rfl | hi
      · first | exact hc0.1 | exact hc0.2.2.2.1
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · first | exact hc0.2.1 | exact hc0.2.2.2.2.1
        · rw [Finset.mem_singleton.mp hi]
          first | exact hc0.2.2.1 | exact hc0.2.2.2.2.2
  rw [hg, zero_smul]

/-- Non-vacuity and non-degeneracy witness on a nontrivial non-abelian group algebra:
`MonoidAlgebra ℚ (DihedralGroup 3)` is nontrivial with trivial Killing radical. -/
theorem exists_killingRadical_eq_bot_monoidAlgebra :
    Nontrivial (MonoidAlgebra ℚ (DihedralGroup 3)) ∧
      killingRadical ℚ (MonoidAlgebra ℚ (DihedralGroup 3)) = ⊥ :=
  ⟨inferInstance, killingRadical_monoidAlgebra_dihedralThree_eq_bot⟩

end DihedralWitness

namespace SweedlerFour

section KillingWitness

variable (R : Type*) [CommRing R]

private noncomputable def reprX : Coalgebra.Repr R (x : SweedlerFour R) Bool :=
  ⟨Finset.univ, fun b ↦ if b then g else x, fun b ↦ if b then x else 1, by
    rw [comul_x, Fintype.sum_bool]
    simp⟩

private noncomputable def reprGx : Coalgebra.Repr R (gx : SweedlerFour R) Bool :=
  ⟨Finset.univ, fun b ↦ if b then 1 else gx, fun b ↦ if b then gx else g, by
    rw [comul_gx, Fintype.sum_bool]
    simp⟩

private lemma adjointRep_x_apply (b : SweedlerFour R) :
    adjointRep R (SweedlerFour R) x b = -(g * b * gx) + x * b := by
  rw [adjointRep_apply_sum (reprX R) b]
  change ∑ i : Bool, (if i then g else x) * b * antipode R (if i then x else 1) = _
  rw [Fintype.sum_bool]
  simp

private lemma adjointRep_gx_apply (b : SweedlerFour R) :
    adjointRep R (SweedlerFour R) gx b = b * x + gx * b * g := by
  rw [adjointRep_apply_sum (reprGx R) b]
  change ∑ i : Bool, (if i then 1 else gx) * b * antipode R (if i then gx else g) = _
  rw [Fintype.sum_bool]
  simp

private lemma trace_eq_sum_coords (f : Module.End R (SweedlerFour R)) :
    LinearMap.trace R (SweedlerFour R) f =
      (f 1).c1 + (f g).cg + (f x).cx + (f gx).cgx := by
  rw [LinearMap.trace_eq_matrix_trace R (SweedlerFour.basis (R := R)), Matrix.trace,
    Fin.sum_univ_four]
  simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, basis_zero, basis_one, basis_two,
    basis_three]
  rw [basis_def]
  simp [finEquiv_def]

/-- The trace of `adjointRep R (SweedlerFour R) x` vanishes identically over any commutative ring
`R`. -/
theorem trace_adjointRep_x :
    LinearMap.trace R (SweedlerFour R) (adjointRep R (SweedlerFour R) x) = 0 := by
  rw [trace_eq_sum_coords]
  simp [adjointRep_x_apply]

/-- The trace of `adjointRep R (SweedlerFour R) gx` vanishes identically over any commutative ring
`R`. -/
theorem trace_adjointRep_gx :
    LinearMap.trace R (SweedlerFour R) (adjointRep R (SweedlerFour R) gx) = 0 := by
  rw [trace_eq_sum_coords]
  simp [adjointRep_gx_apply]

/-- The skew-primitive generator `x` lies in `killingRadical R (SweedlerFour R)` over any
commutative ring `R`. -/
theorem x_mem_killingRadical : (x : SweedlerFour R) ∈ killingRadical R (SweedlerFour R) := by
  rw [mem_killingRadical_iff]
  intro b
  have hxb : (x : SweedlerFour R) * b = (x * b).cx • x + (x * b).cgx • gx := by
    conv_lhs => rw [← basis_decomp (x * b)]
    simp [mul_c1, mul_cg]
  rw [killingForm_apply, hxb, map_add, map_smul, map_smul, map_add, map_smul, map_smul,
    trace_adjointRep_x, trace_adjointRep_gx]
  simp

/-- The product generator `gx` lies in `killingRadical R (SweedlerFour R)` over any commutative
ring `R`. -/
theorem gx_mem_killingRadical : (gx : SweedlerFour R) ∈ killingRadical R (SweedlerFour R) := by
  rw [← g_mul_x]
  exact mul_mem_killingRadical_left (x_mem_killingRadical R) g

/-- Over any nontrivial commutative ring `R`, the Killing radical of `HopfAlgebra.SweedlerFour R`
is non-trivial (`killingRadical R (SweedlerFour R) ≠ ⊥`). -/
theorem killingRadical_ne_bot [Nontrivial R] :
    killingRadical R (SweedlerFour R) ≠ ⊥ := by
  intro hbot
  have hx : (x : SweedlerFour R) = 0 := by
    rw [← Submodule.mem_bot (R := R), ← hbot]
    exact x_mem_killingRadical R
  exact one_ne_zero (congrArg cx hx)

/-- In `HopfAlgebra.SweedlerFour ℚ`, the multiplicative identity `1` does not belong to
`killingRadical ℚ (SweedlerFour ℚ)`. -/
theorem one_notMem_killingRadical_rat :
    (1 : SweedlerFour ℚ) ∉ killingRadical ℚ (SweedlerFour ℚ) := by
  intro h1
  rw [mem_killingRadical_iff] at h1
  have h11 := h1 1
  rw [killingForm_apply, mul_one, adjointRep_one, LinearMap.trace_one, finrank_eq_four] at h11
  norm_num at h11

/-- Degeneracy witness on Sweedler's four-dimensional Hopf algebra `H₄(ℚ)`:
`SweedlerFour ℚ` is nontrivial, `1 ∉ killingRadical`, `x ∈ killingRadical`, and
`killingRadical ℚ (SweedlerFour ℚ) ≠ ⊥`. -/
theorem exists_killingRadical_ne_bot_rat :
    Nontrivial (SweedlerFour ℚ) ∧
      (1 : SweedlerFour ℚ) ∉ killingRadical ℚ (SweedlerFour ℚ) ∧
      (x : SweedlerFour ℚ) ∈ killingRadical ℚ (SweedlerFour ℚ) ∧
      killingRadical ℚ (SweedlerFour ℚ) ≠ ⊥ :=
  ⟨inferInstance, one_notMem_killingRadical_rat, x_mem_killingRadical ℚ, killingRadical_ne_bot ℚ⟩

end KillingWitness

end SweedlerFour

end HopfAlgebra
