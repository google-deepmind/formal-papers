module

public import TauCeti.Algebra.TypeAHeckeAlgebra.ReducedWord
public import TauCeti.GroupTheory.Coxeter.Artin
public import TauCeti.GroupTheory.Coxeter.Hecke.Basic
public import TauCeti.GroupTheory.Coxeter.Hecke.Basis
public import TauCeti.GroupTheory.Coxeter.Hecke.Reverse

/-!
# Extensions of Iwahori–Hecke Algebras of Arbitrary Coxeter Systems

Building on `TauCeti`'s canonical Iwahori–Hecke algebra `CoxeterMatrix.HeckeAlgebra M c`
(`TauCeti.GroupTheory.Coxeter.Hecke.{Basic,Basis,Reverse}`), this module develops additional
structural theory for arbitrary Coxeter matrices $M$, arbitrary Coxeter systems
`cs : CoxeterSystem M W`, and arbitrary commutative semirings and commutative rings $R$:

1. **Ring-homomorphism extensionality, low-order braid forms, Artin–Tits action & scalar
   characters**: `T_comm_of_eq_two`, `T_braid_of_eq_three`, `ringHom_ext`, `artinHom`,
   `scalarChar`, `indexChar`, `signChar`, and unit Matsumoto elements `unitTw`.
2. **Functorial base change**: `ringMap`, `map`, and the base-change algebra equivalence
   `baseChangeAlgEquiv` ($S \otimes_R \mathcal{H}_R(M, c) \simeq_S \mathcal{H}_S(M, c')$).
3. **Injectivity, finiteness, group-algebra specialization, type-$A$ bridge & separation**:
   `Tw_injective`, `algebraMap_injective`, `instNontrivial`, `moduleFinite_of_finite`,
   `groupAlgebraEquiv` and `groupAlgebraEquivOfInvEq`, the bridge `typeAAlgEquiv` to
   `TauCeti.TypeAHeckeAlgebra R q n`, and rank-$1$ vs rank-$2$ separation over $\mathbb{Z}$.

## Main declarations

* `CoxeterMatrix.HeckeAlgebra.T_comm_of_eq_two`,
  `CoxeterMatrix.HeckeAlgebra.T_braid_of_eq_three`, `CoxeterMatrix.HeckeAlgebra.ringHom_ext`:
  low-order braid identities and ring-homomorphism extensionality.
* `CoxeterMatrix.HeckeAlgebra.artinHom`, `CoxeterMatrix.HeckeAlgebra.scalarChar`,
  `CoxeterMatrix.HeckeAlgebra.indexChar`, `CoxeterMatrix.HeckeAlgebra.signChar`,
  `CoxeterMatrix.HeckeAlgebra.unitTw`: Artin–Tits action, one-dimensional characters, and unit
  Matsumoto elements.
* `CoxeterMatrix.HeckeAlgebra.ringMap`, `CoxeterMatrix.HeckeAlgebra.map`,
  `CoxeterMatrix.HeckeAlgebra.baseChangeAlgEquiv`: functorial coefficient change and base change.
* `CoxeterMatrix.HeckeAlgebra.groupAlgebraEquiv`,
  `CoxeterMatrix.HeckeAlgebra.groupAlgebraEquivOfInvEq`,
  `CoxeterMatrix.HeckeAlgebra.typeAAlgEquiv`: group-algebra specialization and type-$A$ bridge.
-/

public section

open scoped TensorProduct
open CoxeterSystem Finsupp

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Left descent in a Coxeter system is decidable via comparison of word lengths. -/
noncomputable instance instDecidableIsLeftDescent (w : W) (i : B) :
    Decidable (cs.IsLeftDescent w i) :=
  inferInstanceAs (Decidable (cs.length (cs.simple i * w) < cs.length w))

/-- Right descent in a Coxeter system is decidable via comparison of word lengths. -/
noncomputable instance instDecidableIsRightDescent (w : W) (i : B) :
    Decidable (cs.IsRightDescent w i) :=
  inferInstanceAs (Decidable (cs.length (w * cs.simple i) < cs.length w))

end CoxeterSystem

namespace CoxeterMatrix.HeckeAlgebra

/-! ### 1. Low-Order Braid Relations & Ring-Homomorphism Extensionality -/

section PresentationExtras
variable {B : Type*} {M : CoxeterMatrix B} {R : Type*} [CommSemiring R] {c : R}

/-- Generators $T_i$ and $T_{i'}$ commute whenever $M_{i, i'} = 2$. -/
theorem T_comm_of_eq_two {i i' : B} (h : M i i' = 2) :
    T M c i * T M c i' = T M c i' * T M c i := by
  have h' : M i' i = 2 := (M.symmetric i' i).trans h
  have hb := prod_map_T_braidWord M c i i'
  rwa [braidWord, h, braidWord, h', TauCeti.prod_map_alternatingWord_two,
    TauCeti.prod_map_alternatingWord_two] at hb

/-- Generators $T_i$ and $T_{i'}$ satisfy $T_i T_{i'} T_i = T_{i'} T_i T_{i'}$ when
$M_{i, i'} = 3$. -/
theorem T_braid_of_eq_three {i i' : B} (h : M i i' = 3) :
    T M c i * T M c i' * T M c i = T M c i' * T M c i * T M c i' := by
  have h' : M i' i = 3 := (M.symmetric i' i).trans h
  have hb := prod_map_T_braidWord M c i i'
  rw [braidWord, h, braidWord, h', TauCeti.prod_map_alternatingWord_three,
    TauCeti.prod_map_alternatingWord_three] at hb
  exact hb.symm

/-- Two ring homomorphisms out of `M.HeckeAlgebra c` agreeing on scalars and on all `T M c i`
are equal. -/
theorem ringHom_ext {D : Type*} [Semiring D] {F G : M.HeckeAlgebra c →+* D}
    (hR : ∀ r : R, F (algebraMap R (M.HeckeAlgebra c) r) =
      G (algebraMap R (M.HeckeAlgebra c) r))
    (hT : ∀ i : B, F (T M c i) = G (T M c i)) : F = G := by
  ext x
  have hx : x ∈ Algebra.adjoin R (Set.range (T M c)) := by rw [adjoin_range_T]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hy => obtain ⟨i, rfl⟩ := hy; exact hT i
  | algebraMap r => exact hR r
  | add a b _ _ ha hb => simp only [map_add, ha, hb]
  | mul a b _ _ ha hb => simp only [map_mul, ha, hb]

end PresentationExtras

/-! ### 2. Artin–Tits Homomorphism, Scalar Characters & Unit Matsumoto Elements -/

section Artin
variable {B : Type*} (M : CoxeterMatrix B) {R : Type*} [CommRing R] (c : R)

/-- Canonical homomorphism from `TauCeti.ArtinGroup M` to `(M.HeckeAlgebra c)ˣ`. -/
def artinHom : TauCeti.ArtinGroup M →* (M.HeckeAlgebra c)ˣ :=
  TauCeti.ArtinGroup.lift M ⟨unitT M c, (TauCeti.ArtinGroup.isLiftable_iff M (unitT M c)).mpr
    fun i i' ↦ Units.ext <| by
      have hcoe (ω : List B) :
          (((ω.map (unitT M c)).prod : (M.HeckeAlgebra c)ˣ) : M.HeckeAlgebra c) =
            (ω.map (T M c)).prod := by
        simpa only [List.map_map, Function.comp_def, Units.coeHom_apply, val_unitT] using
          (Units.coeHom (M.HeckeAlgebra c)).map_list_prod (ω.map (unitT M c))
      rw [hcoe, hcoe]; exact prod_map_T_braidWord M c i i'⟩

/-- `CoxeterMatrix.HeckeAlgebra.artinHom` maps `TauCeti.ArtinGroup.gen M i` to `unitT M c i`. -/
@[simp, grind =] theorem artinHom_gen (i : B) :
    artinHom M c (TauCeti.ArtinGroup.gen M i) = unitT M c i :=
  TauCeti.ArtinGroup.lift_apply_gen M _ i

end Artin

section ScalarCharacters
variable {B : Type*} (M : CoxeterMatrix B)

section CommSemiring
variable {R : Type*} [CommSemiring R] (c u : R)

/-- One-dimensional character sending every $T_i$ to a root $u$ of $u^2 = c u + 1$. -/
def scalarChar (hu : u * u = c * u + 1) : M.HeckeAlgebra c →ₐ[R] R :=
  lift (M := M) (c := c) (fun _ ↦ u) (fun _ ↦ by simpa only [smul_eq_mul] using hu) fun i i' ↦ by
    simp only [braidWord, List.map_const', length_alternatingWord, List.prod_replicate,
      M.symmetric i i']

/-- Evaluation of `CoxeterMatrix.HeckeAlgebra.scalarChar` on a generator `T M c i`. -/
@[simp, grind =] theorem scalarChar_T (hu : u * u = c * u + 1) (i : B) :
    scalarChar M c u hu (T M c i) = u := lift_T _ _ _ i

/-- Any scalar character `scalarChar M c u hu` sends $T_w$ to $u^{\ell(w)}$. -/
@[simp, grind =] theorem scalarChar_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (hu : u * u = c * u + 1) (w : W) :
    scalarChar M c u hu (Tw c cs w) = u ^ cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hcomp : ⇑(scalarChar M c u hu) ∘ T M c = fun _ ↦ u := funext (scalarChar_T M c u hu)
  rw [Tw_wordProd hω, hω.eq, map_list_prod, List.map_map, hcomp, List.map_const',
    List.prod_replicate]

end CommSemiring

section CommRing
variable {R : Type*} [CommRing R] (q : Rˣ)

/-- The **index character** sending every $T_i$ to $q$ when $c = q - q^{-1}$. -/
def indexChar : M.HeckeAlgebra ((q : R) - ↑q⁻¹) →ₐ[R] R :=
  scalarChar M ((q : R) - ↑q⁻¹) (q : R) (by rw [sub_mul, Units.inv_mul, sub_add_cancel])

/-- Definitional equality for `CoxeterMatrix.HeckeAlgebra.indexChar`. -/
lemma indexChar_def :
    indexChar M q = scalarChar M ((q : R) - ↑q⁻¹) (q : R)
      (by rw [sub_mul, Units.inv_mul, sub_add_cancel]) := (rfl)

/-- Evaluation of `CoxeterMatrix.HeckeAlgebra.indexChar` on `T M (q - q⁻¹) i`. -/
@[simp, grind =] theorem indexChar_T (i : B) :
    indexChar M q (T M ((q : R) - ↑q⁻¹) i) = (q : R) := scalarChar_T M _ _ _ i

/-- Evaluation of `CoxeterMatrix.HeckeAlgebra.indexChar` on $T_w$ yields $q^{\ell(w)}$. -/
@[simp] theorem indexChar_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    indexChar M q (Tw ((q : R) - ↑q⁻¹) cs w) = (q : R) ^ cs.length w :=
  scalarChar_Tw M _ _ cs _ w

/-- The **sign character** sending every $T_i$ to $-q^{-1}$ when $c = q - q^{-1}$. -/
def signChar : M.HeckeAlgebra ((q : R) - ↑q⁻¹) →ₐ[R] R :=
  scalarChar M ((q : R) - ↑q⁻¹) (-↑q⁻¹ : R) <| by
    rw [neg_mul_neg, sub_mul, mul_neg, mul_neg, Units.mul_inv]; abel

/-- Definitional equality for `CoxeterMatrix.HeckeAlgebra.signChar`. -/
lemma signChar_def :
    signChar M q = scalarChar M ((q : R) - ↑q⁻¹) (-↑q⁻¹ : R)
      (by rw [neg_mul_neg, sub_mul, mul_neg, mul_neg, Units.mul_inv]; abel) := (rfl)

/-- Evaluation of `CoxeterMatrix.HeckeAlgebra.signChar` on `T M (q - q⁻¹) i`. -/
@[simp, grind =] theorem signChar_T (i : B) :
    signChar M q (T M ((q : R) - ↑q⁻¹) i) = -(↑q⁻¹ : R) := scalarChar_T M _ _ _ i

/-- Evaluation of `CoxeterMatrix.HeckeAlgebra.signChar` on $T_w$ yields $(-q^{-1})^{\ell(w)}$. -/
@[simp] theorem signChar_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W) (w : W) :
    signChar M q (Tw ((q : R) - ↑q⁻¹) cs w) = (-(↑q⁻¹ : R)) ^ cs.length w :=
  scalarChar_Tw M _ _ cs _ w

end CommRing
end ScalarCharacters

section UnitsTw
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {R : Type*} [CommRing R]

/-- Matsumoto basis element $T_w$ packaged as a unit of `M.HeckeAlgebra c`. -/
noncomputable def unitTw (c : R) (cs : CoxeterSystem M W) (w : W) :
    (M.HeckeAlgebra c)ˣ := (isUnit_Tw c cs w).unit

/-- Definitional equality for `CoxeterMatrix.HeckeAlgebra.unitTw`. -/
lemma unitTw_def (c : R) (cs : CoxeterSystem M W) (w : W) :
    unitTw c cs w = (isUnit_Tw c cs w).unit := (rfl)

/-- Underlying algebra element $T_w$ of `CoxeterMatrix.HeckeAlgebra.unitTw`. -/
@[simp, grind =] theorem coe_unitTw {c : R} (cs : CoxeterSystem M W) (w : W) :
    (unitTw c cs w : M.HeckeAlgebra c) = Tw c cs w := IsUnit.unit_spec (isUnit_Tw c cs w)

end UnitsTw

/-! ### 3. Functorial Base Change -/

section BaseChange
variable {B : Type*} (M : CoxeterMatrix B)
variable {R : Type*} [CommSemiring R] {c : R} {S : Type*} [CommSemiring S] {c' : S}

/-- Functoriality of `CoxeterMatrix.HeckeAlgebra` along a ring homomorphism `f : R →+* S`
satisfying `f c = c'`. -/
def ringMap {f : R →+* S} (hf : f c = c') :
    M.HeckeAlgebra c →+* M.HeckeAlgebra c' :=
  let _ : Algebra R S := f.toAlgebra
  have halg : algebraMap R S c = c' := hf
  (lift (M := M) (c := c) (A := M.HeckeAlgebra c') (fun i ↦ T M c' i)
    (fun i ↦ by rw [T_mul_self, ← halg, IsScalarTower.algebraMap_smul])
    (fun i i' ↦ prod_map_T_braidWord M c' i i')).toRingHom

/-- `CoxeterMatrix.HeckeAlgebra.ringMap` sends `T M c i` to `T M c' i`. -/
@[simp, grind =] theorem ringMap_T {f : R →+* S} (hf : f c = c') (i : B) :
    ringMap M hf (T M c i) = T M c' i := by
  let _ : Algebra R S := f.toAlgebra; exact lift_T (fun j ↦ T M c' j) _ _ i

/-- `CoxeterMatrix.HeckeAlgebra.ringMap` intertwines `algebraMap` with `f`. -/
@[simp, grind =] theorem ringMap_algebraMap {f : R →+* S} (hf : f c = c') (r : R) :
    ringMap M hf (algebraMap R (M.HeckeAlgebra c) r) =
      algebraMap S (M.HeckeAlgebra c') (f r) := by
  let _ : Algebra R S := f.toAlgebra
  change (lift (M := M) (c := c) (A := M.HeckeAlgebra c') (fun i ↦ T M c' i) _ _)
    (algebraMap R _ r) = _
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply R S (M.HeckeAlgebra c')]; rfl

/-- `CoxeterMatrix.HeckeAlgebra.ringMap` sends $T_w$ over $R$ to $T_w$ over $S$. -/
@[simp, grind =] theorem ringMap_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W)
    {f : R →+* S} (hf : f c = c') (w : W) : ringMap M hf (Tw c cs w) = Tw c' cs w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hcomp : ⇑(ringMap M hf) ∘ T M c = T M c' := funext (ringMap_T M hf)
  rw [Tw_wordProd hω, Tw_wordProd hω, map_list_prod, List.map_map, hcomp]

/-- Functoriality on identities: `ringMap` on `RingHom.id` is `RingHom.id`. -/
@[simp] theorem ringMap_id (hc : RingHom.id R c = c) :
    ringMap M hc = RingHom.id (M.HeckeAlgebra c) :=
  ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

/-- Functoriality on compositions: `ringMap` preserves `RingHom.comp`. -/
@[simp] theorem ringMap_comp {T₀ : Type*} [CommSemiring T₀] {c'' : T₀}
    {f : R →+* S} {g : S →+* T₀} (hf : f c = c') (hg : g c' = c'') :
    (ringMap M hg).comp (ringMap M hf) =
      ringMap M (show (g.comp f) c = c'' by simp [hf, hg]) :=
  ringHom_ext (fun _ ↦ by simp) (fun _ ↦ by simp)

section AlgebraMap
variable [Algebra R S]

/-- Coefficient-change $R$-algebra homomorphism along `algebraMap R S c = c'`. -/
def map (h : algebraMap R S c = c') :
    M.HeckeAlgebra c →ₐ[R] M.HeckeAlgebra c' :=
  lift (M := M) (c := c) (fun i ↦ T M c' i) (fun i ↦ by rw [T_mul_self, ← h, algebraMap_smul])
    (fun i i' ↦ prod_map_T_braidWord M c' i i')

/-- Definitional equality for `CoxeterMatrix.HeckeAlgebra.map`. -/
lemma map_def (h : algebraMap R S c = c') :
    map M h = lift (M := M) (c := c) (fun i ↦ T M c' i)
      (fun i ↦ by rw [T_mul_self, ← h, algebraMap_smul])
      (fun i i' ↦ prod_map_T_braidWord M c' i i') := (rfl)

/-- `CoxeterMatrix.HeckeAlgebra.map` sends `T M c i` to `T M c' i`. -/
@[simp, grind =] theorem map_T (h : algebraMap R S c = c') (i : B) :
    map M h (T M c i) = T M c' i := lift_T _ _ _ i

/-- `CoxeterMatrix.HeckeAlgebra.map` sends $T_w$ over $R$ to $T_w$ over $S$. -/
@[simp, grind =] theorem map_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (h : algebraMap R S c = c') (w : W) : map M h (Tw c cs w) = Tw c' cs w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hcomp : ⇑(map M h) ∘ T M c = T M c' := funext (map_T M h)
  rw [Tw_wordProd hω, Tw_wordProd hω, map_list_prod, List.map_map, hcomp]

/-- Functoriality on identities: `map` for `R = S` is `AlgHom.id`. -/
@[simp] theorem map_id (h : algebraMap R R c = c) :
    map M h = AlgHom.id R (M.HeckeAlgebra c) := hom_ext fun _ ↦ by simp

/-- Functoriality on compositions: `map` preserves composition in a tower. -/
@[simp] theorem map_comp {T₀ : Type*} [CommSemiring T₀] [Algebra R T₀] [Algebra S T₀]
    [IsScalarTower R S T₀] {c'' : T₀}
    (h : algebraMap R S c = c') (h' : algebraMap S T₀ c' = c'') :
    ((map M h').restrictScalars R).comp (map M h) =
      map M (by rw [IsScalarTower.algebraMap_apply R S T₀, h, h']) := hom_ext fun _ ↦ by simp

private def ofBaseChange (h : algebraMap R S c = c') :
    S ⊗[R] M.HeckeAlgebra c →ₐ[S] M.HeckeAlgebra c' :=
  Algebra.TensorProduct.lift (Algebra.ofId S _) (map M h) fun s _ ↦ by
    rw [Algebra.ofId_apply]; exact Algebra.commute_algebraMap_left s _

private def toBaseChange (h : algebraMap R S c = c') :
    M.HeckeAlgebra c' →ₐ[S] S ⊗[R] M.HeckeAlgebra c :=
  lift (M := M) (c := c') (fun i ↦ 1 ⊗ₜ[R] T M c i)
    (fun i ↦ by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, T_mul_self, TensorProduct.tmul_add,
        ← h, algebraMap_smul, TensorProduct.tmul_smul, Algebra.TensorProduct.one_def])
    fun i i' ↦ by
      have hprod (ω : List B) :
          (ω.map (fun j ↦ (1 : S) ⊗ₜ[R] T M c j)).prod = 1 ⊗ₜ[R] (ω.map (T M c)).prod := by
        induction ω with
        | nil => rfl
        | cons j ω ih =>
          rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
            Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [hprod, hprod, prod_map_T_braidWord]

/-- **Base-change isomorphism**: $S \otimes_R \mathcal{H}_R(M, c) \simeq_{\text{$S$-alg}}
\mathcal{H}_S(M, c')$ when `algebraMap R S c = c'`. -/
noncomputable def baseChangeAlgEquiv (h : algebraMap R S c = c') :
    S ⊗[R] M.HeckeAlgebra c ≃ₐ[S] M.HeckeAlgebra c' :=
  AlgEquiv.ofAlgHom (ofBaseChange M h) (toBaseChange M h)
    (hom_ext fun i ↦ by simp [toBaseChange, ofBaseChange, Algebra.ofId_apply])
    (Algebra.TensorProduct.ext (Subsingleton.elim _ _)
      (hom_ext fun i ↦ by simp [toBaseChange, ofBaseChange, Algebra.ofId_apply]))

/-- Forward action of `baseChangeAlgEquiv` on a pure tensor $s \otimes x$. -/
@[simp, grind =] theorem baseChangeAlgEquiv_tmul (h : algebraMap R S c = c') (s : S)
    (x : M.HeckeAlgebra c) : baseChangeAlgEquiv M h (s ⊗ₜ x) = s • map M h x := by
  simp [baseChangeAlgEquiv, ofBaseChange, Algebra.ofId_apply, Algebra.smul_def]

/-- Inverse action of `baseChangeAlgEquiv` on a generator `T M c' i`. -/
@[simp, grind =] theorem baseChangeAlgEquiv_symm_T (h : algebraMap R S c = c') (i : B) :
    (baseChangeAlgEquiv M h).symm (T M c' i) = 1 ⊗ₜ[R] T M c i := lift_T _ _ _ i

/-- Inverse action of `baseChangeAlgEquiv` on a Matsumoto element $T_w$. -/
@[simp, grind =] theorem baseChangeAlgEquiv_symm_Tw {W : Type*} [Group W] (cs : CoxeterSystem M W)
    (h : algebraMap R S c = c') (w : W) :
    (baseChangeAlgEquiv M h).symm (Tw c' cs w) = 1 ⊗ₜ[R] Tw c cs w := by
  rw [← map_Tw M cs h w, AlgEquiv.symm_apply_eq, baseChangeAlgEquiv_tmul, one_smul]

end AlgebraMap
end BaseChange

/-! ### 4. Basis Corollaries -/

section BasisCorollaries
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} {R : Type*} [CommSemiring R] {c : R}

/-- Over a nontrivial commutative semiring `R`, the map $w \mapsto T_w$ is injective. -/
theorem Tw_injective (cs : CoxeterSystem M W) [Nontrivial R] :
    Function.Injective (Tw c cs : W → M.HeckeAlgebra c) := by
  rw [← coe_basisTw]; exact (basisTw c cs).injective

variable (M R c) in
/-- `algebraMap R (M.HeckeAlgebra c)` is injective. -/
theorem algebraMap_injective :
    Function.Injective (algebraMap R (M.HeckeAlgebra c)) := fun r₁ r₂ h ↦ by
  have h1 := congrArg (fun x ↦ (basisTw c M.toCoxeterSystem).repr x 1) h
  simpa only [Algebra.algebraMap_eq_smul_one, ← Tw_one c M.toCoxeterSystem, ← coe_basisTw,
    map_smul, Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
    Finsupp.single_eq_same] using h1

/-- Over a nontrivial commutative semiring `R`, `M.HeckeAlgebra c` is nontrivial. -/
instance instNontrivial [Nontrivial R] : Nontrivial (M.HeckeAlgebra c) :=
  (algebraMap_injective M R c).nontrivial

/-- When $W$ is finite, `M.HeckeAlgebra c` is a finite $R$-module. -/
theorem moduleFinite_of_finite (cs : CoxeterSystem M W) [Finite W] :
    Module.Finite R (M.HeckeAlgebra c) := by
  let _ := Fintype.ofFinite W; exact Module.Finite.of_basis (basisTw c cs)

end BasisCorollaries

/-! ### 5. Group-Algebra Specialization ($c = 0$ and $q = q^{-1}$) -/

section GroupAlgebra
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommSemiring R] {c : R}

private noncomputable def toGroupAlgebra (hc : c = 0) :
    M.HeckeAlgebra c →ₐ[R] MonoidAlgebra R W :=
  lift (M := M) (c := c) (fun i ↦ MonoidAlgebra.single (cs.simple i) 1)
    (fun i ↦ by
      rw [hc, zero_smul, zero_add, MonoidAlgebra.single_mul_single,
        cs.simple_mul_simple_self, one_mul, MonoidAlgebra.one_def])
    fun i i' ↦ by
      have hprod (ω : List B) :
          (ω.map (fun j ↦ MonoidAlgebra.single (cs.simple j) (1 : R))).prod =
            MonoidAlgebra.single (cs.wordProd ω) 1 := by
        simpa only [List.map_map, Function.comp_def, MonoidAlgebra.of_apply, wordProd] using
          ((MonoidAlgebra.of R W).map_list_prod (ω.map cs.simple)).symm
      rw [hprod, hprod, cs.wordProd_braidWord_eq]

private theorem toGroupAlgebra_Tw (hc : c = 0) (w : W) :
    toGroupAlgebra cs hc (Tw c cs w) = MonoidAlgebra.single w 1 := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  rw [Tw_wordProd hω, map_list_prod, List.map_map]
  simp only [Function.comp_def, toGroupAlgebra, lift_T]
  simpa only [List.map_map, Function.comp_def, MonoidAlgebra.of_apply, wordProd] using
    ((MonoidAlgebra.of R W).map_list_prod (ω.map cs.simple)).symm

private theorem toGroupAlgebra_bijective (hc : c = 0) :
    Function.Bijective (toGroupAlgebra cs hc) := by
  let e := (basisTw c cs).equiv (MonoidAlgebra.basis W R) (Equiv.refl W)
  have he : (toGroupAlgebra cs hc).toLinearMap = e.toLinearMap :=
    (basisTw c cs).ext fun w ↦ by
      simpa [e, toGroupAlgebra_Tw] using
        (Module.Basis.equiv_apply (basisTw c cs) w (MonoidAlgebra.basis W R) (Equiv.refl W)).symm
  rw [show ⇑(toGroupAlgebra cs hc) = ⇑e from congrArg DFunLike.coe he]; exact e.bijective

/-- **Group-algebra specialization at $c = 0$**: canonical $R$-algebra isomorphism with
`MonoidAlgebra R W` for any `cs : CoxeterSystem M W`. -/
noncomputable def groupAlgebraEquiv (hc : c = 0) :
    M.HeckeAlgebra c ≃ₐ[R] MonoidAlgebra R W :=
  AlgEquiv.ofBijective (toGroupAlgebra cs hc) (toGroupAlgebra_bijective cs hc)

/-- `groupAlgebraEquiv` sends `T M c i` to `MonoidAlgebra.single (cs.simple i) 1`. -/
@[simp, grind =] theorem groupAlgebraEquiv_T (hc : c = 0) (i : B) :
    groupAlgebraEquiv cs hc (T M c i) = MonoidAlgebra.single (cs.simple i) 1 := lift_T _ _ _ i

/-- `groupAlgebraEquiv` sends `Tw c cs w` to `MonoidAlgebra.single w 1`. -/
@[simp, grind =] theorem groupAlgebraEquiv_Tw (hc : c = 0) (w : W) :
    groupAlgebraEquiv cs hc (Tw c cs w) = MonoidAlgebra.single w 1 := toGroupAlgebra_Tw cs hc w

/-- Inverse of `groupAlgebraEquiv` sends `single w r` to `r • Tw c cs w`. -/
@[simp, grind =] theorem groupAlgebraEquiv_symm_single (hc : c = 0) (w : W) (r : R) :
    (groupAlgebraEquiv cs hc).symm (MonoidAlgebra.single w r) = r • Tw c cs w := by
  apply (groupAlgebraEquiv cs hc).injective; simp

end GroupAlgebra

section GroupAlgebraInvEq
variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
variable {R : Type*} [CommRing R] {q : Rˣ}

/-- Group-algebra specialization at a unit parameter satisfying $q = q^{-1}$. -/
noncomputable def groupAlgebraEquivOfInvEq (hq : q = q⁻¹) :
    M.HeckeAlgebra ((q : R) - ↑q⁻¹) ≃ₐ[R] MonoidAlgebra R W :=
  groupAlgebraEquiv cs (sub_eq_zero.mpr (congrArg Units.val hq))

/-- `groupAlgebraEquivOfInvEq` sends `T M (q - q⁻¹) i` to `MonoidAlgebra.single s_i 1`. -/
@[simp, grind =] theorem groupAlgebraEquivOfInvEq_T (hq : q = q⁻¹) (i : B) :
    groupAlgebraEquivOfInvEq cs hq (T M ((q : R) - ↑q⁻¹) i) =
      MonoidAlgebra.single (cs.simple i) 1 := groupAlgebraEquiv_T cs _ i

/-- `groupAlgebraEquivOfInvEq` sends `Tw (q - q⁻¹) cs w` to `MonoidAlgebra.single w 1`. -/
@[simp, grind =] theorem groupAlgebraEquivOfInvEq_Tw (hq : q = q⁻¹) (w : W) :
    groupAlgebraEquivOfInvEq cs hq (Tw ((q : R) - ↑q⁻¹) cs w) = MonoidAlgebra.single w 1 :=
  groupAlgebraEquiv_Tw cs _ w

/-- Inverse of `groupAlgebraEquivOfInvEq` sends `single w r` to `r • Tw (q - q⁻¹) cs w`. -/
@[simp, grind =] theorem groupAlgebraEquivOfInvEq_symm_single (hq : q = q⁻¹) (w : W) (r : R) :
    (groupAlgebraEquivOfInvEq cs hq).symm (MonoidAlgebra.single w r) =
      r • Tw ((q : R) - ↑q⁻¹) cs w := groupAlgebraEquiv_symm_single cs _ w r

end GroupAlgebraInvEq

/-! ### 6. Canonical Bridge to `TauCeti.TypeAHeckeAlgebra` -/

section TypeABridge
variable (R : Type*) [CommRing R] (q : Rˣ) (n : ℕ)

private def toTypeA :
    (CoxeterMatrix.A (n - 1)).HeckeAlgebra ((q : R) - ↑q⁻¹) →ₐ[R]
      TauCeti.TypeAHeckeAlgebra R q n :=
  lift (M := CoxeterMatrix.A (n - 1)) (c := (q : R) - ↑q⁻¹)
    (fun i ↦ TauCeti.TypeAHeckeAlgebra.T q i)
    (fun i ↦ TauCeti.TypeAHeckeAlgebra.T_mul_self i)
    (fun i j ↦ TauCeti.TypeAHeckeAlgebra.prod_map_T_braidWord i j)

private def ofTypeA :
    TauCeti.TypeAHeckeAlgebra R q n →ₐ[R]
      (CoxeterMatrix.A (n - 1)).HeckeAlgebra ((q : R) - ↑q⁻¹) :=
  TauCeti.TypeAHeckeAlgebra.lift (fun i ↦ T (CoxeterMatrix.A (n - 1)) ((q : R) - ↑q⁻¹) i)
    (fun i ↦ T_mul_self (CoxeterMatrix.A (n - 1)) ((q : R) - ↑q⁻¹) i)
    (fun h ↦ T_braid_of_eq_three (TauCeti.coxeterMatrixA_eq_three (.inl h)))
    (fun h ↦ T_comm_of_eq_two (TauCeti.coxeterMatrixA_eq_two (.inl h)))

/-- **Type-$A$ Bridge**: canonical isomorphism with `TauCeti.TypeAHeckeAlgebra R q n`. -/
def typeAAlgEquiv :
    (CoxeterMatrix.A (n - 1)).HeckeAlgebra ((q : R) - ↑q⁻¹) ≃ₐ[R]
      TauCeti.TypeAHeckeAlgebra R q n :=
  AlgEquiv.ofAlgHom (toTypeA R q n) (ofTypeA R q n)
    (TauCeti.TypeAHeckeAlgebra.hom_ext fun i ↦ by simp [toTypeA, ofTypeA])
    (hom_ext fun i ↦ by simp [toTypeA, ofTypeA])

variable {R q n}

/-- `typeAAlgEquiv` sends `T` to `TauCeti.TypeAHeckeAlgebra.T`. -/
@[simp, grind =] theorem typeAAlgEquiv_T (i : Fin (n - 1)) :
    typeAAlgEquiv R q n (T (CoxeterMatrix.A (n - 1)) ((q : R) - ↑q⁻¹) i) =
      TauCeti.TypeAHeckeAlgebra.T q i := lift_T _ _ _ i

/-- Inverse of `typeAAlgEquiv` sends `TypeAHeckeAlgebra.T` to `T`. -/
@[simp, grind =] theorem typeAAlgEquiv_symm_T (i : Fin (n - 1)) :
    (typeAAlgEquiv R q n).symm (TauCeti.TypeAHeckeAlgebra.T q i) =
      T (CoxeterMatrix.A (n - 1)) ((q : R) - ↑q⁻¹) i := TauCeti.TypeAHeckeAlgebra.lift_T _ _ _ _ i

/-- `typeAAlgEquiv` sends `Tw` to `TauCeti.TypeAHeckeAlgebra.Tw`. -/
@[simp, grind =] theorem typeAAlgEquiv_Tw {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    typeAAlgEquiv R q n (Tw ((q : R) - ↑q⁻¹) cs w) =
      TauCeti.TypeAHeckeAlgebra.Tw q cs w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  have hcomp : ⇑(typeAAlgEquiv R q n) ∘
      T (CoxeterMatrix.A (n - 1)) (R := R) ((q : R) - ↑q⁻¹) =
      TauCeti.TypeAHeckeAlgebra.T (R := R) q := funext typeAAlgEquiv_T
  rw [Tw_wordProd hω, TauCeti.TypeAHeckeAlgebra.Tw_wordProd cs hω,
    map_list_prod, List.map_map, hcomp]

/-- Inverse of `typeAAlgEquiv` sends `TypeAHeckeAlgebra.Tw` to `Tw`. -/
@[simp, grind =] theorem typeAAlgEquiv_symm_Tw {W : Type*} [Group W]
    (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W) (w : W) :
    (typeAAlgEquiv R q n).symm (TauCeti.TypeAHeckeAlgebra.Tw q cs w) =
      Tw ((q : R) - ↑q⁻¹) cs w := by rw [AlgEquiv.symm_apply_eq, typeAAlgEquiv_Tw]

end TypeABridge

/-! ### 7. Separation Witnesses: Rank-1 Commutativity vs Rank-2 Noncommutativity -/

section SeparationWitnesses

/-- In rank $1$ (`CoxeterMatrix.A 1`), `(CoxeterMatrix.A 1).HeckeAlgebra c` is commutative over
any commutative semiring $R$. -/
theorem mul_comm_of_coxeterMatrixA_one {R : Type*} [CommSemiring R] (c : R)
    (x y : (CoxeterMatrix.A 1).HeckeAlgebra c) : x * y = y * x := by
  have hmem (z : (CoxeterMatrix.A 1).HeckeAlgebra c) :
      z ∈ Algebra.adjoin R (Set.range (T (CoxeterMatrix.A 1) c)) := by
    rw [adjoin_range_T]; trivial
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem y) ?_).eq
  rintro _ ⟨j, rfl⟩
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (hmem x) ?_).symm
  rintro _ ⟨i, rfl⟩; rw [Subsingleton.elim i j]

/-- In rank $2$ (`CoxeterMatrix.A 2`), $T_0$ and $T_1$ do not commute over any nontrivial
commutative semiring $R$. -/
theorem T_zero_mul_T_one_ne_of_coxeterMatrixA_two {R : Type*} [CommSemiring R] [Nontrivial R]
    (c : R) :
    T (CoxeterMatrix.A 2) c 0 * T (CoxeterMatrix.A 2) c 1 ≠
      T (CoxeterMatrix.A 2) c 1 * T (CoxeterMatrix.A 2) c 0 := by
  let cs := (CoxeterMatrix.A 2).toCoxeterSystem
  have hM01 : CoxeterMatrix.A 2 0 1 = 3 := TauCeti.coxeterMatrixA_eq_three (.inl rfl)
  have hM10 : CoxeterMatrix.A 2 1 0 = 3 := TauCeti.coxeterMatrixA_eq_three (.inr rfl)
  have hred01 : cs.IsReduced (alternatingWord (0 : Fin 2) 1 2) :=
    cs.isReduced_alternatingWord (.inl (by omega))
  have hred10 : cs.IsReduced (alternatingWord (1 : Fin 2) 0 2) :=
    cs.isReduced_alternatingWord (.inl (by omega))
  intro heq
  rw [← TauCeti.prod_map_alternatingWord_two (T (CoxeterMatrix.A 2) c) 0 1, ← Tw_wordProd hred01,
    ← TauCeti.prod_map_alternatingWord_two (T (CoxeterMatrix.A 2) c) 1 0,
    ← Tw_wordProd hred10] at heq
  have hw := Tw_injective cs heq
  rw [wordProd, wordProd, TauCeti.prod_map_alternatingWord_two cs.simple 0 1,
    TauCeti.prod_map_alternatingWord_two cs.simple 1 0] at hw
  have hsq : (cs.simple 0 * cs.simple 1) ^ 2 = 1 := by
    calc (cs.simple 0 * cs.simple 1) ^ 2
        = (cs.simple 0 * cs.simple 1) * (cs.simple 1 * cs.simple 0) := by rw [sq, hw]
      _ = cs.simple 0 * (cs.simple 1 * cs.simple 1) * cs.simple 0 := by group
      _ = 1 := by simp
  have hdvd : orderOf (cs.simple 0 * cs.simple 1) ∣ 2 := orderOf_dvd_of_pow_eq_one hsq
  rw [cs.orderOf_simple_mul_simple 0 1, hM01] at hdvd; omega

/-- Over $\mathbb{Z}$, `(CoxeterMatrix.A 2).HeckeAlgebra c` is noncommutative for every
$c \in \mathbb{Z}$. -/
theorem exists_mul_ne_mul_coxeterMatrixA_two_int (c : ℤ) :
    ∃ x y : (CoxeterMatrix.A 2).HeckeAlgebra c, x * y ≠ y * x :=
  ⟨T (CoxeterMatrix.A 2) c 0, T (CoxeterMatrix.A 2) c 1,
    T_zero_mul_T_one_ne_of_coxeterMatrixA_two c⟩

end SeparationWitnesses

end CoxeterMatrix.HeckeAlgebra
