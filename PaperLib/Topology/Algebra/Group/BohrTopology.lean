module

public import PaperLib.Topology.Algebra.Group.ComfortRoss

import Mathlib.Algebra.Category.Grp.Injective

/-!
# The Bohr Topology on Abelian Groups

For an abelian group $G$, the **Bohr topology** $G^\sharp$ (`Bohr G`) is the coarsest topology
making every algebraic homomorphism $\chi : G \to \mathbb{R}/\mathbb{Z}$ continuous — equivalently,
the initial topology induced by the evaluation map
$\mathrm{ev}_G : G^\sharp \to (\mathrm{Hom}(G, \mathbb{R}/\mathbb{Z}) \to \mathbb{R}/\mathbb{Z})$.

Using the divisibility of $\mathbb{R}/\mathbb{Z}$ via Baer's injectivity criterion and the
Comfort–Ross duality theorem (`PaperLib.Topology.Algebra.Group.ComfortRoss`), this module
establishes the core topological-group theory of the Bohr functor $G \mapsto G^\sharp$:
precompactness, Hausdorffness, maximality among precompact Hausdorff abelian group topologies,
character identification, subgroup closedness and embeddings, quotient commutation
$(G/H)^\sharp \simeqₜ+ G^\sharp / H^\sharp$, openness of surjective Bohr morphisms, commutation
with finite products, and zero-dimensionality (total separatedness) of bounded-exponent Bohr groups.

## Main declarations

* `AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq`,
  `AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero`,
  `AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne`: character extension along injective
  homomorphisms and algebraic character separation via divisibility of $\mathbb{R}/\mathbb{Z}$.
* `Bohr`, `Bohr.toBohr`, `Bohr.ofBohr`, `Bohr.evalChar`, `Bohr.instTopologicalSpace`,
  `Bohr.isInducing_evalChar`, `Bohr.isEmbedding_evalChar`, `Bohr.continuous_iff_forall_addChar`,
  `Bohr.instIsTopologicalAddGroup`, `Bohr.instT2Space`, `Bohr.instIsPrecompact`: type wrapper,
  Bohr topology, topological group structure, Hausdorffness, and precompactness.
* `Bohr.continuous_character`, `Bohr.toContinuousChar`, `Bohr.characterEquiv`, `Bohr.map`,
  `Bohr.congr`: identification of continuous Bohr characters with all algebraic characters and
  functoriality of $G \mapsto G^\sharp$.
* `Bohr.continuous_toBohr_iff`, `Bohr.continuous_toBohr_of_discrete`,
  `Bohr.continuous_ofBohr_of_isPrecompact`, `Bohr.ofBohrHom`, `Bohr.liftOfIsPrecompact`,
  `Bohr.continuousAddEquivOfIsPrecompact`, `Bohr.discreteTopology_iff_finite`: comparison
  with discrete and precompact Hausdorff abelian group topologies, universal property of the Bohr
  topology, and discreteness criterion.
* `Bohr.isInducing_map_of_injective`, `Bohr.isEmbedding_map_of_injective`,
  `Bohr.isClosed_addSubgroup`, `Bohr.isClosed_range_map`, `Bohr.isClosedEmbedding_map_of_injective`,
  `Bohr.addSubgroupContinuousAddEquiv`: inheritance of the Bohr topology by subgroups and closedness
  of every subgroup.
* `Bohr.quotientContinuousAddEquiv`, `Bohr.isOpenMap_map_of_surjective`,
  `Bohr.isQuotientMap_map_of_surjective`, `Bohr.map_ker_eq_map_toBohr`,
  `Bohr.quotientKerContinuousAddEquiv`: Bohr–quotient commutation
  $(G/H)^\sharp \simeqₜ+ G^\sharp / H^\sharp$ and openness of surjective Bohr maps.
* `Bohr.prodContinuousAddEquiv`, `Bohr.piContinuousAddEquiv`: commutation of the Bohr functor with
  binary and finite products.
* `Bohr.zeroDimensionalSpace_of_exponentExists`, `Bohr.totallySeparatedSpace_of_exponentExists`:
  zero-dimensionality and total separatedness of bounded-exponent Bohr groups.
* Concrete positive and negative witnesses on `ℤ`, `ZMod 2`, `UnitAddCircle`, `ℝ`, and
  `ℕ → ZMod 2`.

## References

* María V. Ferrer, Salvador Hernández-Muñoz, Luis Javier Hernández-Paricio, *Weak split
  extensions of topological Abelian groups*, arXiv:2606.08069 (2026) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Function Set Topology

/-! ### Algebraic Character Extension and Separation into $\mathbb{R}/\mathbb{Z}$ -/

namespace AddCommGroup

/-- **Character extension along an injective homomorphism**: because $\mathbb{R}/\mathbb{Z}$ is a
divisible abelian group (hence an injective $\mathbb{Z}$-module by Baer's criterion), every
homomorphism $\chi : G \to \mathbb{R}/\mathbb{Z}$ extends along any injective homomorphism
$f : G \to H$ to a homomorphism $\psi : H \to \mathbb{R}/\mathbb{Z}$ satisfying
$\psi \circ f = \chi$. -/
theorem exists_addMonoidHom_unitAddCircle_comp_eq {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {f : G →+ H} (hf : Injective f) (χ : G →+ UnitAddCircle) :
    ∃ ψ : H →+ UnitAddCircle, ψ.comp f = χ :=
  (Module.Baer.of_isDivisibleBy UnitAddCircle).extension_property_addMonoidHom f hf χ

private lemma unitAddCircle_coe_ne_zero_of_pos_of_lt_one {r : ℝ} (h0 : 0 < r) (h1 : r < 1) :
    (r : UnitAddCircle) ≠ 0 := by
  intro hr
  rw [AddCircle.coe_eq_zero_iff] at hr
  rcases hr with ⟨k, hk⟩
  simp only [zsmul_eq_mul, mul_one] at hk
  have hk0 : (0 : ℤ) < k := by exact_mod_cast hk.symm ▸ h0
  have hk1 : k < (1 : ℤ) := by exact_mod_cast hk.symm ▸ h1
  omega

/-- **Algebraic character separation from zero**: for every nonzero element $x$ of an abelian group
$G$, there exists a homomorphism $\chi : G \to \mathbb{R}/\mathbb{Z}$ with $\chi(x) \neq 0$. -/
theorem exists_addMonoidHom_unitAddCircle_apply_ne_zero {G : Type*} [AddCommGroup G]
    {x : G} (hx : x ≠ 0) :
    ∃ χ : G →+ UnitAddCircle, χ x ≠ 0 := by
  by_cases hord : addOrderOf x = 0
  · let φ : ℤ →+ G := zmultiplesHom G x
    have hφ_inj : Injective φ := by
      refine (injective_iff_map_eq_zero φ).mpr fun k hk ↦ ?_
      change k • x = 0 at hk
      have habs : k.natAbs • x = 0 := by
        rcases Int.natAbs_eq k with h | h
        · exact_mod_cast h ▸ hk
        · have hneg : (-k) • x = 0 := by rw [neg_zsmul, hk, neg_zero]
          have heq : (k.natAbs : ℤ) = -k := by omega
          exact_mod_cast heq ▸ hneg
      have hdvd : addOrderOf x ∣ k.natAbs := addOrderOf_dvd_of_nsmul_eq_zero habs
      rw [hord, zero_dvd_iff] at hdvd
      exact Int.natAbs_eq_zero.mp hdvd
    let g : ℤ →+ UnitAddCircle := zmultiplesHom UnitAddCircle ((1 / 2 : ℝ) : UnitAddCircle)
    obtain ⟨χ, hχ⟩ := exists_addMonoidHom_unitAddCircle_comp_eq hφ_inj g
    refine ⟨χ, ?_⟩
    have hval : χ x = ((1 / 2 : ℝ) : UnitAddCircle) := by
      have h1 := DFunLike.congr_fun hχ 1
      simpa [φ, g] using h1
    rw [hval]
    exact unitAddCircle_coe_ne_zero_of_pos_of_lt_one (by norm_num) (by norm_num)
  · set n : ℕ := addOrderOf x
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hord
    have _ : NeZero n := ⟨hord⟩
    have hn_gt_one : 1 < n := by
      have hne1 : n ≠ 1 := fun h1 ↦ hx <| by
        have hmul := addOrderOf_nsmul_eq_zero x
        rwa [show addOrderOf x = 1 from h1, one_nsmul] at hmul
      omega
    have hnx : (n : ℤ) • x = 0 := by
      rw [natCast_zsmul]
      exact addOrderOf_nsmul_eq_zero x
    let φ : ZMod n →+ G := ZMod.lift n ⟨zmultiplesHom G x, hnx⟩
    have hφ_inj : Injective φ := by
      refine (injective_iff_map_eq_zero φ).mpr fun a ha ↦ ?_
      have h1 : φ ((a.val : ℤ) : ZMod n) = (a.val : ℤ) • x :=
        ZMod.lift_coe n ⟨zmultiplesHom G x, hnx⟩ (a.val : ℤ)
      rw [Int.cast_natCast, ZMod.natCast_zmod_val, natCast_zsmul] at h1
      have hval : a.val • x = 0 := h1.symm.trans ha
      have hdvd : n ∣ a.val := addOrderOf_dvd_of_nsmul_eq_zero hval
      have hzero : a.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd a.val_lt
      exact (ZMod.val_eq_zero a).mp hzero
    let u : UnitAddCircle := ((1 / (n : ℝ) : ℝ) : UnitAddCircle)
    have hnu : (n : ℤ) • u = 0 := by
      rw [natCast_zsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul]
      have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hord
      rw [mul_one_div_cancel hnr, AddCircle.coe_period]
    let g : ZMod n →+ UnitAddCircle := ZMod.lift n ⟨zmultiplesHom UnitAddCircle u, hnu⟩
    obtain ⟨χ, hχ⟩ := exists_addMonoidHom_unitAddCircle_comp_eq hφ_inj g
    refine ⟨χ, ?_⟩
    have hφ1 : φ (1 : ZMod n) = x := by
      have h := ZMod.lift_coe n ⟨zmultiplesHom G x, hnx⟩ (1 : ℤ)
      simpa [φ] using h
    have hg1 : g (1 : ZMod n) = u := by
      have h := ZMod.lift_coe n ⟨zmultiplesHom UnitAddCircle u, hnu⟩ (1 : ℤ)
      simpa [g] using h
    have hval : χ x = u := by
      have h1 := DFunLike.congr_fun hχ (1 : ZMod n)
      simpa [hφ1, hg1] using h1
    rw [hval]
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hnr_gt_one : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt_one
    exact unitAddCircle_coe_ne_zero_of_pos_of_lt_one (one_div_pos.mpr hnr_pos)
      ((div_lt_one hnr_pos).mpr hnr_gt_one)

/-- **Algebraic character separation**: distinct elements of an abelian group $G$ are separated by
an algebraic homomorphism $\chi : G \to \mathbb{R}/\mathbb{Z}$. -/
theorem exists_addMonoidHom_unitAddCircle_apply_ne {G : Type*} [AddCommGroup G]
    {x y : G} (hxy : x ≠ y) :
    ∃ χ : G →+ UnitAddCircle, χ x ≠ χ y := by
  obtain ⟨χ, hχ⟩ := exists_addMonoidHom_unitAddCircle_apply_ne_zero (sub_ne_zero.mpr hxy)
  exact ⟨χ, fun h ↦ hχ (by rw [map_sub, h, sub_self])⟩

end AddCommGroup

/-! ### The `Bohr` Type Wrapper and Bohr Topology -/

/-- Type synonym equipping an abelian group $G$ with its **Bohr topology** $G^\sharp$, the coarsest
topology making every algebraic homomorphism $\chi : G \to \mathbb{R}/\mathbb{Z}$ continuous. -/
@[ext]
structure Bohr (G : Type*) where
  /-- The underlying element of $G$. -/
  toVal : G

namespace Bohr

section AlgebraicStructure

variable {G : Type*}

/-- The underlying bijection `Bohr G ≃ G`. -/
def equiv (G : Type*) : Bohr G ≃ G where
  toFun := Bohr.toVal
  invFun := Bohr.mk
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem equiv_apply (x : Bohr G) : equiv G x = x.toVal := rfl

@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G).symm g = Bohr.mk g := rfl

/-- `Bohr G` is nontrivial whenever `G` is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (Bohr G) :=
  (equiv G).symm.injective.nontrivial

/-- `Bohr G` is subsingleton whenever `G` is subsingleton. -/
instance instSubsingleton [Subsingleton G] : Subsingleton (Bohr G) :=
  (equiv G).subsingleton

/-- `Bohr G` is finite whenever `G` is finite. -/
instance instFinite [Finite G] : Finite (Bohr G) :=
  Finite.of_equiv G (equiv G).symm

/-- `Bohr G` is infinite whenever `G` is infinite. -/
instance instInfinite [Infinite G] : Infinite (Bohr G) :=
  Infinite.of_surjective (equiv G) (equiv G).surjective

variable [AddCommGroup G]

/-- The additive commutative group structure on `Bohr G`, transported identically from `G`. -/
instance instAddCommGroup : AddCommGroup (Bohr G) where
  add x y := ⟨x.toVal + y.toVal⟩
  zero := ⟨0⟩
  neg x := ⟨-x.toVal⟩
  sub x y := ⟨x.toVal - y.toVal⟩
  nsmul n x := ⟨n • x.toVal⟩
  zsmul k x := ⟨k • x.toVal⟩
  add_assoc _ _ _ := Bohr.ext (add_assoc _ _ _)
  zero_add _ := Bohr.ext (zero_add _)
  add_zero _ := Bohr.ext (add_zero _)
  nsmul_zero _ := Bohr.ext (zero_nsmul _)
  nsmul_succ _ _ := Bohr.ext (succ_nsmul _ _)
  zsmul_zero' _ := Bohr.ext (zero_zsmul _)
  zsmul_succ' n x := Bohr.ext <| by
    change ((n + 1 : ℤ) • x.toVal) = (n : ℤ) • x.toVal + x.toVal
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := Bohr.ext <| by
    change (Int.negSucc n • x.toVal) = -(((n.succ : ℕ) : ℤ) • x.toVal)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  sub_eq_add_neg _ _ := Bohr.ext (sub_eq_add_neg _ _)
  neg_add_cancel _ := Bohr.ext (neg_add_cancel _)
  add_comm _ _ := Bohr.ext (add_comm _ _)

/-- The canonical additive group isomorphism `G ≃+ Bohr G`. -/
def toBohr : G ≃+ Bohr G where
  toFun := Bohr.mk
  invFun := Bohr.toVal
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- The canonical additive group isomorphism `Bohr G ≃+ G`. -/
def ofBohr : Bohr G ≃+ G where
  toFun := Bohr.toVal
  invFun := Bohr.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =]
theorem toBohr_ofBohr (x : Bohr G) : toBohr (ofBohr x) = x := rfl

@[simp, grind =]
theorem ofBohr_toBohr (g : G) : ofBohr (toBohr g) = g := rfl

@[simp]
theorem toBohr_symm : (toBohr (G := G)).symm = ofBohr := rfl

@[simp]
theorem ofBohr_symm : (ofBohr (G := G)).symm = toBohr := rfl

@[simp]
theorem toVal_toBohr (g : G) : (toBohr g).toVal = g := rfl

theorem ofBohr_def (x : Bohr G) : ofBohr x = x.toVal := rfl

theorem toBohr_def (g : G) : toBohr g = Bohr.mk g := rfl

/-- Canonical evaluation homomorphism
`Bohr G →+ ((G →+ UnitAddCircle) → UnitAddCircle)` sending `x` to `fun χ ↦ χ (ofBohr x)`. -/
def evalChar : Bohr G →+ ((G →+ UnitAddCircle) → UnitAddCircle) where
  toFun x χ := χ (ofBohr x)
  map_zero' := funext fun χ ↦ by simp
  map_add' x y := funext fun χ ↦ by simp

@[simp, grind =]
theorem evalChar_apply (x : Bohr G) (χ : G →+ UnitAddCircle) :
    evalChar x χ = χ (ofBohr x) := rfl

/-- The **Bohr topology** on `Bohr G`: the initial topology induced by `evalChar`. -/
instance instTopologicalSpace : TopologicalSpace (Bohr G) :=
  TopologicalSpace.induced (evalChar (G := G)) inferInstance

/-- `evalChar` is topology-inducing by definition of the Bohr topology. -/
theorem isInducing_evalChar : IsInducing (evalChar (G := G)) := ⟨rfl⟩

/-- `evalChar` is continuous. -/
theorem continuous_evalChar : Continuous (evalChar (G := G)) :=
  isInducing_evalChar.continuous

/-- `evalChar` is injective by algebraic character separation. -/
theorem injective_evalChar : Injective (evalChar (G := G)) := by
  intro x y h
  by_contra hxy
  obtain ⟨χ, hχ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne
    (ofBohr.injective.ne hxy)
  exact hχ (congrFun h χ)

/-- `evalChar` is a topological embedding into the compact torus
`(G →+ UnitAddCircle) → UnitAddCircle`. -/
theorem isEmbedding_evalChar : IsEmbedding (evalChar (G := G)) :=
  ⟨isInducing_evalChar, injective_evalChar⟩

/-- Continuity into `Bohr G` is characterized by continuity after composing with every algebraic
character `χ : G →+ UnitAddCircle`. -/
theorem continuous_iff_forall_addChar {X : Type*} [TopologicalSpace X] {f : X → Bohr G} :
    Continuous f ↔ ∀ χ : G →+ UnitAddCircle, Continuous (fun x ↦ χ (ofBohr (f x))) :=
  isInducing_evalChar.continuous_iff.trans continuous_pi_iff

/-- Every algebraic character `χ : G →+ UnitAddCircle` is continuous on `Bohr G`. -/
theorem continuous_character (χ : G →+ UnitAddCircle) :
    Continuous (fun x : Bohr G ↦ χ (ofBohr x)) :=
  (continuous_apply χ).comp continuous_evalChar

/-- `Bohr G` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (Bohr G) where
  continuous_add := continuous_iff_forall_addChar.mpr fun χ ↦ by
    have heq : (fun p : Bohr G × Bohr G ↦ χ (ofBohr (p.1 + p.2))) =
        fun p ↦ χ (ofBohr p.1) + χ (ofBohr p.2) := funext fun p ↦ by simp
    rw [heq]
    exact ((continuous_character χ).comp continuous_fst).add
      ((continuous_character χ).comp continuous_snd)
  continuous_neg := continuous_iff_forall_addChar.mpr fun χ ↦ by
    have heq : (fun x : Bohr G ↦ χ (ofBohr (-x))) = fun x ↦ -χ (ofBohr x) :=
      funext fun x ↦ by simp
    rw [heq]
    exact (continuous_character χ).neg

/-- `Bohr G` is Hausdorff, as it embeds into the Hausdorff product
`(G →+ UnitAddCircle) → UnitAddCircle`. -/
instance instT2Space : T2Space (Bohr G) :=
  isEmbedding_evalChar.t2Space

/-- `Bohr G` is precompact, as it embeds into the compact torus
`(G →+ UnitAddCircle) → UnitAddCircle`. -/
instance instIsPrecompact : TopologicalAddGroup.IsPrecompact (Bohr G) :=
  TopologicalAddGroup.IsPrecompact.of_isInducing evalChar isInducing_evalChar
    (TopologicalAddGroup.IsPrecompact.of_compactSpace _)

end AlgebraicStructure

/-! ### Character Identification and Functoriality -/

section CharactersAndFunctor

variable {G H K : Type*} [AddCommGroup G] [AddCommGroup H] [AddCommGroup K]

/-- View an algebraic character `χ : G →+ UnitAddCircle` as a continuous character on `Bohr G`. -/
def toContinuousChar (χ : G →+ UnitAddCircle) : Bohr G →ₜ+ UnitAddCircle where
  toFun x := χ (ofBohr x)
  map_zero' := by simp
  map_add' x y := by simp
  continuous_toFun := continuous_character χ

@[simp, grind =]
theorem toContinuousChar_apply (χ : G →+ UnitAddCircle) (x : Bohr G) :
    toContinuousChar χ x = χ (ofBohr x) := rfl

/-- The continuous characters `Bohr G →ₜ+ UnitAddCircle` coincide canonically with all algebraic
homomorphisms `G →+ UnitAddCircle`. -/
def characterEquiv : (Bohr G →ₜ+ UnitAddCircle) ≃+ (G →+ UnitAddCircle) where
  toFun φ := φ.toAddMonoidHom.comp toBohr.toAddMonoidHom
  invFun := toContinuousChar
  left_inv φ := ContinuousAddMonoidHom.ext fun x ↦ by simp
  right_inv χ := AddMonoidHom.ext fun g ↦ by simp
  map_add' φ₁ φ₂ := AddMonoidHom.ext fun g ↦ rfl

@[simp, grind =]
theorem characterEquiv_apply (φ : Bohr G →ₜ+ UnitAddCircle) (g : G) :
    characterEquiv φ g = φ (toBohr g) := rfl

@[simp, grind =]
theorem characterEquiv_symm_apply (χ : G →+ UnitAddCircle) (x : Bohr G) :
    characterEquiv.symm χ x = χ (ofBohr x) := rfl

/-- Functorial action of an additive homomorphism `f : G →+ H` on Bohr groups:
every algebraic homomorphism becomes continuous for the Bohr topologies. -/
def map (f : G →+ H) : Bohr G →ₜ+ Bohr H where
  toFun x := toBohr (f (ofBohr x))
  map_zero' := by simp
  map_add' x y := by simp
  continuous_toFun := continuous_iff_forall_addChar.mpr fun χ ↦ by
    simpa [AddMonoidHom.comp_apply] using continuous_character (χ.comp f)

@[simp, grind =]
theorem map_apply (f : G →+ H) (x : Bohr G) : map f x = toBohr (f (ofBohr x)) := rfl

@[simp]
theorem map_toBohr (f : G →+ H) (g : G) : map f (toBohr g) = toBohr (f g) := rfl

@[simp]
theorem ofBohr_map (f : G →+ H) (x : Bohr G) : ofBohr (map f x) = f (ofBohr x) := rfl

@[simp]
theorem map_id : map (AddMonoidHom.id G) = ContinuousAddMonoidHom.id (Bohr G) := by
  ext x; rfl

@[simp]
theorem map_comp (g : H →+ K) (f : G →+ H) : map (g.comp f) = (map g).comp (map f) := by
  ext x; rfl

theorem map_injective {f : G →+ H} (hf : Injective f) : Injective (map f) :=
  toBohr.injective.comp (hf.comp ofBohr.injective)

theorem map_surjective {f : G →+ H} (hf : Surjective f) : Surjective (map f) :=
  toBohr.surjective.comp (hf.comp ofBohr.surjective)

theorem map_bijective {f : G →+ H} (hf : Bijective f) : Bijective (map f) :=
  ⟨map_injective hf.1, map_surjective hf.2⟩

/-- Functorial topological additive group isomorphism `Bohr G ≃ₜ+ Bohr H` induced by an algebraic
isomorphism `e : G ≃+ H`. -/
def congr (e : G ≃+ H) : Bohr G ≃ₜ+ Bohr H where
  toFun := map e.toAddMonoidHom
  invFun := map e.symm.toAddMonoidHom
  left_inv x := by simp
  right_inv y := by simp
  map_add' x y := map_add (map e.toAddMonoidHom) x y
  continuous_toFun := (map e.toAddMonoidHom).continuous
  continuous_invFun := (map e.symm.toAddMonoidHom).continuous

@[simp, grind =]
theorem congr_apply (e : G ≃+ H) (x : Bohr G) : congr e x = toBohr (e (ofBohr x)) := rfl

@[simp, grind =]
theorem congr_symm_apply (e : G ≃+ H) (y : Bohr H) :
    (congr e).symm y = toBohr (e.symm (ofBohr y)) := rfl

@[simp]
theorem congr_refl : congr (AddEquiv.refl G) = ContinuousAddEquiv.refl (Bohr G) := by
  ext x; rfl

@[simp]
theorem congr_trans (e₁ : G ≃+ H) (e₂ : H ≃+ K) :
    congr (e₁.trans e₂) = (congr e₁).trans (congr e₂) := by
  ext x; rfl

@[simp]
theorem congr_symm (e : G ≃+ H) : congr e.symm = (congr e).symm := by
  ext y; rfl

end CharactersAndFunctor

/-! ### Comparison with Other Topologies and Universal Property -/

section ComparisonAndUniversal

/-- For any topology on `G`, `toBohr : G → Bohr G` is continuous iff every algebraic character
`G →+ UnitAddCircle` is continuous. -/
theorem continuous_toBohr_iff {G : Type*} [AddCommGroup G] [TopologicalSpace G] :
    Continuous (toBohr (G := G)) ↔ ∀ χ : G →+ UnitAddCircle, Continuous χ :=
  continuous_iff_forall_addChar

/-- The Bohr topology on `G` is coarser than the discrete topology: `toBohr : G → Bohr G` is
continuous whenever `G` is discrete. -/
theorem continuous_toBohr_of_discrete {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : Continuous (toBohr (G := G)) :=
  continuous_of_discreteTopology

/-- **Maximality of the Bohr topology among precompact Hausdorff topologies**: for any precompact
Hausdorff abelian topological group `G`, the identity map `ofBohr : Bohr G → G` is continuous. -/
theorem continuous_ofBohr_of_isPrecompact {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [TopologicalAddGroup.IsPrecompact G] :
    Continuous (ofBohr (G := G)) := by
  have hemb := TopologicalAddGroup.isEmbedding_evalAddCharacterHom_of_isPrecompact G
  rw [hemb.isInducing.continuous_iff]
  refine (PointwiseContinuousMap.continuous_iff_forall_eval.mpr fun χ ↦ ?_).subtype_mk _
  simpa [TopologicalAddGroup.evalAddCharacterHom_apply] using
    continuous_character (TopologicalAddGroup.PointwiseAddCharacterGroup.toContinuousAddMonoidHom
      χ).toAddMonoidHom

/-- The canonical continuous homomorphism `Bohr G →ₜ+ G` when `G` is a precompact Hausdorff abelian
topological group. -/
def ofBohrHom (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [T2Space G] [TopologicalAddGroup.IsPrecompact G] : Bohr G →ₜ+ G where
  toFun := ofBohr
  map_zero' := map_zero ofBohr
  map_add' := map_add ofBohr
  continuous_toFun := continuous_ofBohr_of_isPrecompact

@[simp, grind =]
theorem ofBohrHom_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [TopologicalAddGroup.IsPrecompact G] (x : Bohr G) :
    ofBohrHom G x = ofBohr x := rfl

/-- **Universal property of the Bohr topology**: every algebraic homomorphism `f : G →+ H` into a
precompact Hausdorff abelian topological group `H` is continuous as a map `Bohr G →ₜ+ H`. -/
def liftOfIsPrecompact {G H : Type*} [AddCommGroup G] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] [TopologicalAddGroup.IsPrecompact H]
    (f : G →+ H) : Bohr G →ₜ+ H :=
  (ofBohrHom H).comp (map f)

@[simp, grind =]
theorem liftOfIsPrecompact_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [TopologicalSpace H] [IsTopologicalAddGroup H] [T2Space H]
    [TopologicalAddGroup.IsPrecompact H] (f : G →+ H) (x : Bohr G) :
    liftOfIsPrecompact f x = f (ofBohr x) := rfl

/-- If `G` is a precompact Hausdorff abelian topological group on which every algebraic character
`G →+ UnitAddCircle` is continuous, then `G` carries its own Bohr topology: `Bohr G ≃ₜ+ G`. -/
def continuousAddEquivOfIsPrecompact {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [T2Space G] [TopologicalAddGroup.IsPrecompact G]
    (hchar : ∀ χ : G →+ UnitAddCircle, Continuous χ) : Bohr G ≃ₜ+ G where
  toAddEquiv := ofBohr
  continuous_toFun := continuous_ofBohr_of_isPrecompact
  continuous_invFun := continuous_toBohr_iff.mpr hchar

@[simp, grind =]
theorem continuousAddEquivOfIsPrecompact_apply {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [TopologicalAddGroup.IsPrecompact G]
    (hchar : ∀ χ : G →+ UnitAddCircle, Continuous χ) (x : Bohr G) :
    continuousAddEquivOfIsPrecompact hchar x = ofBohr x := rfl

@[simp, grind =]
theorem continuousAddEquivOfIsPrecompact_symm_apply {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]
    [TopologicalAddGroup.IsPrecompact G]
    (hchar : ∀ χ : G →+ UnitAddCircle, Continuous χ) (g : G) :
    (continuousAddEquivOfIsPrecompact hchar).symm g = toBohr g := rfl

/-- The Bohr topology on an abelian group `G` is discrete if and only if `G` is finite. -/
theorem discreteTopology_iff_finite (G : Type*) [AddCommGroup G] :
    DiscreteTopology (Bohr G) ↔ Finite G := by
  constructor
  · intro hdisc
    have h0 : ({0} : Set (Bohr G)) ∈ 𝓝 (0 : Bohr G) := isOpen_discrete _ |>.mem_nhds rfl
    obtain ⟨F, hF⟩ :=
      (TopologicalAddGroup.isPrecompact_iff (Bohr G)).mp inferInstance {0} h0
    have hfin : (Set.univ : Set (Bohr G)).Finite := by
      rw [← hF]
      refine F.finite_toSet.biUnion fun g _ ↦ ?_
      simp
    have _ : Finite (Bohr G) := Set.finite_univ_iff.mp hfin
    exact Finite.of_equiv (Bohr G) (equiv G)
  · intro _
    exact Finite.instDiscreteTopology

end ComparisonAndUniversal

/-! ### Subgroups, Closedness, and Embeddings -/

section SubgroupsAndEmbeddings

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Every injective homomorphism `f : G →+ H` induces a topology-inducing map `Bohr G →ₜ+ Bohr H`:
the Bohr topology is inherited by subgroups. -/
theorem isInducing_map_of_injective {f : G →+ H} (hf : Injective f) :
    IsInducing (map f) := by
  rw [isInducing_iff]
  apply le_antisymm
  · exact (map f).continuous.le_induced
  · rw [← continuous_id_iff_le]
    let tInd : TopologicalSpace (Bohr G) := TopologicalSpace.induced (map f) inferInstance
    change @Continuous (Bohr G) (Bohr G) tInd instTopologicalSpace id
    rw [@continuous_iff_forall_addChar G _ (Bohr G) tInd]
    intro χ
    obtain ⟨ψ, hψ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_comp_eq hf χ
    have hfac : (fun x : Bohr G ↦ χ (ofBohr (id x))) =
        (fun y : Bohr H ↦ ψ (ofBohr y)) ∘ map f := by
      funext x
      have hx := DFunLike.congr_fun hψ (ofBohr x)
      simpa [AddMonoidHom.comp_apply] using hx.symm
    rw [hfac]
    exact (continuous_character ψ).comp
      (@continuous_induced_dom _ _ (map f) inferInstance)

/-- Every injective homomorphism `f : G →+ H` induces a topological embedding
`Bohr G →ₜ+ Bohr H`. -/
theorem isEmbedding_map_of_injective {f : G →+ H} (hf : Injective f) :
    IsEmbedding (map f) :=
  ⟨isInducing_map_of_injective hf, map_injective hf⟩

/-- Every additive subgroup of `Bohr G` is closed in the Bohr topology. -/
theorem isClosed_addSubgroup (S : AddSubgroup (Bohr G)) : IsClosed (S : Set (Bohr G)) := by
  let H : AddSubgroup G := S.map ofBohr.toAddMonoidHom
  have hmem : ∀ x : Bohr G, x ∈ S ↔ ofBohr x ∈ H := fun x ↦ by
    simp only [H, AddSubgroup.mem_map, AddEquiv.coe_toAddMonoidHom]
    exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hyx⟩ ↦ ofBohr.injective hyx ▸ hy⟩
  have hEq : (S : Set (Bohr G)) =
      ⋂ χ : G ⧸ H →+ UnitAddCircle,
        (fun x : Bohr G ↦ χ (QuotientAddGroup.mk (ofBohr x))) ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro hx χ
      have hq : (QuotientAddGroup.mk (ofBohr x) : G ⧸ H) = 0 :=
        (QuotientAddGroup.eq_zero_iff (ofBohr x)).mpr ((hmem x).mp hx)
      rw [hq, map_zero]
    · intro hall
      by_contra hx
      have hq : (QuotientAddGroup.mk (ofBohr x) : G ⧸ H) ≠ 0 :=
        fun h0 ↦ hx ((hmem x).mpr ((QuotientAddGroup.eq_zero_iff (ofBohr x)).mp h0))
      obtain ⟨χ, hχ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero hq
      exact hχ (hall χ)
  rw [hEq]
  refine isClosed_iInter fun χ ↦ isClosed_singleton.preimage ?_
  simpa [AddMonoidHom.comp_apply] using continuous_character (χ.comp (QuotientAddGroup.mk' H))

/-- The image of any Bohr morphism `Bohr.map f` is closed in `Bohr H`. -/
theorem isClosed_range_map (f : G →+ H) : IsClosed (Set.range (map f)) := by
  simpa [AddMonoidHom.coe_range] using isClosed_addSubgroup (map f).toAddMonoidHom.range

/-- Every injective homomorphism `f : G →+ H` induces a closed topological embedding
`Bohr G →ₜ+ Bohr H`. -/
theorem isClosedEmbedding_map_of_injective {f : G →+ H} (hf : Injective f) :
    IsClosedEmbedding (map f) :=
  ⟨isEmbedding_map_of_injective hf, isClosed_range_map f⟩

/-- For any subgroup `H ≤ G`, `Bohr H` is canonically topologically isomorphic to the subgroup
`H.map (toBohr : G →+ Bohr G)` with its subspace topology from `Bohr G`. -/
def addSubgroupContinuousAddEquiv (H : AddSubgroup G) :
    Bohr H ≃ₜ+ H.map (toBohr (G := G) : G →+ Bohr G) where
  toFun x := ⟨toBohr (ofBohr x).val, ⟨(ofBohr x).val, (ofBohr x).property, rfl⟩⟩
  invFun y := toBohr ⟨ofBohr y.val, by
    rcases y.property with ⟨g, hg, hgy⟩
    simpa [← hgy] using hg⟩
  left_inv x := by ext; rfl
  right_inv y := by ext; rfl
  map_add' x y := by ext; rfl
  continuous_toFun := (map H.subtype).continuous.subtype_mk _
  continuous_invFun := by
    have hind : IsInducing (map H.subtype) := isInducing_map_of_injective H.subtype_injective
    rw [hind.continuous_iff]
    exact continuous_subtypeVal

@[simp, grind =]
theorem addSubgroupContinuousAddEquiv_apply (H : AddSubgroup G) (x : Bohr H) :
    (addSubgroupContinuousAddEquiv H x : Bohr G) = toBohr (ofBohr x).val := rfl

@[simp, grind =]
theorem addSubgroupContinuousAddEquiv_symm_apply (H : AddSubgroup G)
    (y : H.map (toBohr (G := G) : G →+ Bohr G)) :
    ((ofBohr ((addSubgroupContinuousAddEquiv H).symm y) : H) : G) = ofBohr y.val := rfl

end SubgroupsAndEmbeddings

/-! ### Quotients and Openness of Surjective Bohr Morphisms -/

section Quotients

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

private lemma t2Space_quotient_bohr (S : AddSubgroup (Bohr G)) : T2Space (Bohr G ⧸ S) := by
  have h0_closed : IsClosed ({0} : Set (Bohr G ⧸ S)) := by
    rw [← (QuotientAddGroup.isQuotientMap_mk S).isClosed_preimage]
    have hpre : (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ S) ⁻¹' {0} = (S : Set (Bohr G)) := by
      ext x
      simp [QuotientAddGroup.eq_zero_iff]
    rw [hpre]
    exact isClosed_addSubgroup S
  exact IsTopologicalAddGroup.t2Space_iff_zero_closed.mpr h0_closed

/-- **Bohr–quotient commutation theorem**: for every subgroup $K \le G$, the Bohr topology on the
quotient $G / K$ coincides canonically with the quotient topology of $G^\sharp / K^\sharp$. -/
def quotientContinuousAddEquiv (K : AddSubgroup G) :
    Bohr (G ⧸ K) ≃ₜ+ Bohr G ⧸ (K.map (toBohr (G := G) : G →+ Bohr G)) :=
  let K' : AddSubgroup (Bohr G) := K.map (toBohr (G := G) : G →+ Bohr G)
  let eQ : G ⧸ K ≃+ Bohr G ⧸ K' := QuotientAddGroup.congr K K' (toBohr (G := G)) rfl
  let eAlg : Bohr (G ⧸ K) ≃+ Bohr G ⧸ K' := (ofBohr (G := G ⧸ K)).trans eQ
  { toAddEquiv := eAlg
    continuous_toFun := by
      have _ : T2Space (Bohr G ⧸ K') := t2Space_quotient_bohr K'
      exact (liftOfIsPrecompact eQ.toAddMonoidHom).continuous
    continuous_invFun := by
      refine (QuotientAddGroup.isQuotientMap_mk K').continuous_iff.mpr ?_
      change Continuous (⇑eAlg.symm ∘ (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ K'))
      have hcomp :
          (⇑eAlg.symm ∘ (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ K')) =
          map (QuotientAddGroup.mk' K) := by
        funext x
        change toBohr (eQ.symm (QuotientAddGroup.mk x)) = toBohr (QuotientAddGroup.mk (ofBohr x))
        have hx : (QuotientAddGroup.mk x : Bohr G ⧸ K') = eQ (QuotientAddGroup.mk (ofBohr x)) :=
          rfl
        rw [hx, eQ.symm_apply_apply]
      rw [hcomp]
      exact (map (QuotientAddGroup.mk' K)).continuous }

@[simp, grind =]
theorem quotientContinuousAddEquiv_toBohr_mk (K : AddSubgroup G) (g : G) :
    quotientContinuousAddEquiv K (toBohr (QuotientAddGroup.mk g)) =
      QuotientAddGroup.mk (toBohr g) := rfl

@[simp, grind =]
theorem quotientContinuousAddEquiv_symm_mk (K : AddSubgroup G) (x : Bohr G) :
    (quotientContinuousAddEquiv K).symm (QuotientAddGroup.mk x) =
      toBohr (QuotientAddGroup.mk (ofBohr x)) := by
  let K' : AddSubgroup (Bohr G) := K.map (toBohr (G := G) : G →+ Bohr G)
  let eQ : G ⧸ K ≃+ Bohr G ⧸ K' := QuotientAddGroup.congr K K' (toBohr (G := G)) rfl
  change toBohr (eQ.symm (QuotientAddGroup.mk x)) = toBohr (QuotientAddGroup.mk (ofBohr x))
  have hx : (QuotientAddGroup.mk x : Bohr G ⧸ K') = eQ (QuotientAddGroup.mk (ofBohr x)) := rfl
  rw [hx, eQ.symm_apply_apply]

/-- Every surjective homomorphism `f : G →+ H` induces an open map
`Bohr.map f : Bohr G →ₜ+ Bohr H`. -/
theorem isOpenMap_map_of_surjective {f : G →+ H} (hf : Surjective f) :
    IsOpenMap (map f) := by
  let K : AddSubgroup G := f.ker
  let K' : AddSubgroup (Bohr G) := K.map (toBohr (G := G) : G →+ Bohr G)
  let eKer : G ⧸ K ≃+ H := QuotientAddGroup.quotientKerEquivOfSurjective f hf
  have hfac : (map f : Bohr G → Bohr H) =
      (congr eKer) ∘ (quotientContinuousAddEquiv K).symm ∘
        (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ K') := by
    funext x
    change toBohr (f (ofBohr x)) =
      congr eKer ((quotientContinuousAddEquiv K).symm (QuotientAddGroup.mk x))
    rw [quotientContinuousAddEquiv_symm_mk, congr_apply, ofBohr_toBohr]
    rfl
  rw [hfac]
  exact (congr eKer).toHomeomorph.isOpenMap.comp
    ((quotientContinuousAddEquiv K).symm.toHomeomorph.isOpenMap.comp
      QuotientAddGroup.isOpenMap_coe)

/-- Every surjective homomorphism `f : G →+ H` induces a quotient map
`Bohr.map f : Bohr G →ₜ+ Bohr H`. -/
theorem isQuotientMap_map_of_surjective {f : G →+ H} (hf : Surjective f) :
    IsQuotientMap (map f) :=
  (isOpenMap_map_of_surjective hf).isQuotientMap (map f).continuous (map_surjective hf)

/-- The kernel of `Bohr.map f` is the image of `f.ker` under `Bohr.toBohr`. -/
theorem map_ker_eq_map_toBohr (f : G →+ H) :
    f.ker.map (toBohr (G := G) : G →+ Bohr G) = (map f : Bohr G →+ Bohr H).ker := by
  ext x
  simp only [AddSubgroup.mem_map, AddMonoidHom.mem_ker]
  constructor
  · rintro ⟨g, hg, rfl⟩
    change toBohr (f g) = 0
    rw [hg, map_zero]
  · intro hx
    refine ⟨ofBohr x, ?_, toBohr_ofBohr x⟩
    change toBohr (f (ofBohr x)) = 0 at hx
    exact toBohr.injective (hx.trans (map_zero toBohr).symm)

/-- First topological isomorphism theorem for Bohr morphisms: for any surjective `f : G →+ H`,
`Bohr G ⧸ (map f : Bohr G →+ Bohr H).ker ≃ₜ+ Bohr H`. -/
def quotientKerContinuousAddEquiv {f : G →+ H} (hf : Surjective f) :
    Bohr G ⧸ (map f : Bohr G →+ Bohr H).ker ≃ₜ+ Bohr H :=
  let K' : AddSubgroup (Bohr G) := f.ker.map (toBohr (G := G) : G →+ Bohr G)
  let eEq : Bohr G ⧸ (map f : Bohr G →+ Bohr H).ker ≃+ Bohr G ⧸ K' :=
    QuotientAddGroup.quotientAddEquivOfEq (map_ker_eq_map_toBohr f).symm
  let eSub : Bohr G ⧸ (map f : Bohr G →+ Bohr H).ker ≃ₜ+ Bohr G ⧸ K' :=
    { toAddEquiv := eEq
      continuous_toFun := by
        refine (QuotientAddGroup.isQuotientMap_mk
          (map f : Bohr G →+ Bohr H).ker).continuous_iff.mpr ?_
        change Continuous (⇑eEq ∘
          (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ (map f : Bohr G →+ Bohr H).ker))
        have hcomp :
            (⇑eEq ∘ (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ (map f : Bohr G →+ Bohr H).ker)) =
            (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ K') := by
          funext x; rfl
        rw [hcomp]
        exact QuotientAddGroup.continuous_mk
      continuous_invFun := by
        refine (QuotientAddGroup.isQuotientMap_mk K').continuous_iff.mpr ?_
        change Continuous (⇑eEq.symm ∘ (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ K'))
        have hcomp :
            (⇑eEq.symm ∘ (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ K')) =
            (QuotientAddGroup.mk : Bohr G → Bohr G ⧸ (map f : Bohr G →+ Bohr H).ker) := by
          funext x; rfl
        rw [hcomp]
        exact QuotientAddGroup.continuous_mk }
  eSub.trans ((quotientContinuousAddEquiv f.ker).symm.trans
    (congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf)))

@[simp, grind =]
theorem quotientKerContinuousAddEquiv_mk {f : G →+ H} (hf : Surjective f) (x : Bohr G) :
    quotientKerContinuousAddEquiv hf (QuotientAddGroup.mk x) = map f x := by
  change congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf)
    ((quotientContinuousAddEquiv f.ker).symm (QuotientAddGroup.mk x)) = map f x
  rw [quotientContinuousAddEquiv_symm_mk, congr_apply, ofBohr_toBohr]
  rfl

end Quotients

/-! ### Commutation with Finite Products -/

section FiniteProducts

/-- Binary product commutation: `Bohr (G × H) ≃ₜ+ Bohr G × Bohr H`. -/
def prodContinuousAddEquiv (G H : Type*) [AddCommGroup G] [AddCommGroup H] :
    Bohr (G × H) ≃ₜ+ Bohr G × Bohr H where
  toFun x := (toBohr (ofBohr x).1, toBohr (ofBohr x).2)
  invFun p := toBohr (ofBohr p.1, ofBohr p.2)
  left_inv x := by apply ofBohr.injective; ext <;> rfl
  right_inv p := by ext <;> rfl
  map_add' x y := by ext <;> rfl
  continuous_toFun :=
    (map (AddMonoidHom.fst G H)).continuous.prodMk (map (AddMonoidHom.snd G H)).continuous
  continuous_invFun := continuous_iff_forall_addChar.mpr fun χ ↦ by
    have hsplit : (fun p : Bohr G × Bohr H ↦ χ (ofBohr (toBohr (ofBohr p.1, ofBohr p.2)))) =
        fun p ↦ (χ.comp (AddMonoidHom.inl G H)) (ofBohr p.1) +
          (χ.comp (AddMonoidHom.inr G H)) (ofBohr p.2) := by
      funext p
      simp only [ofBohr_toBohr, AddMonoidHom.comp_apply, AddMonoidHom.inl_apply,
        AddMonoidHom.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
    rw [hsplit]
    exact ((continuous_character (χ.comp (AddMonoidHom.inl G H))).comp continuous_fst).add
      ((continuous_character (χ.comp (AddMonoidHom.inr G H))).comp continuous_snd)

@[simp, grind =]
theorem prodContinuousAddEquiv_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (x : Bohr (G × H)) :
    prodContinuousAddEquiv G H x = (toBohr (ofBohr x).1, toBohr (ofBohr x).2) := rfl

@[simp, grind =]
theorem prodContinuousAddEquiv_symm_apply {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (p : Bohr G × Bohr H) :
    (prodContinuousAddEquiv G H).symm p = toBohr (ofBohr p.1, ofBohr p.2) := rfl

/-- Finite product commutation: for any finite index type `ι`,
`Bohr (∀ i, G i) ≃ₜ+ ∀ i, Bohr (G i)`. -/
def piContinuousAddEquiv {ι : Type*} [Finite ι] (G : ι → Type*) [∀ i, AddCommGroup (G i)] :
    Bohr (∀ i, G i) ≃ₜ+ ∀ i, Bohr (G i) where
  toFun x i := toBohr (ofBohr x i)
  invFun f := toBohr fun i ↦ ofBohr (f i)
  left_inv x := by apply ofBohr.injective; funext i; rfl
  right_inv f := by funext i; rfl
  map_add' x y := by funext i; rfl
  continuous_toFun := continuous_pi fun i ↦ (map (Pi.evalAddMonoidHom G i)).continuous
  continuous_invFun := by
    classical
    have _ : Fintype ι := Fintype.ofFinite ι
    refine continuous_iff_forall_addChar.mpr fun χ ↦ ?_
    let singleHom : ∀ i : ι, G i →+ (∀ j, G j) := fun i ↦
      { toFun := Pi.single i
        map_zero' := Pi.single_zero i
        map_add' := Pi.single_add i }
    have hsplit : (fun f : ∀ i, Bohr (G i) ↦ χ (ofBohr (toBohr fun i ↦ ofBohr (f i)))) =
        fun f ↦ ∑ i : ι, (χ.comp (singleHom i)) (ofBohr (f i)) := by
      funext f
      simp only [ofBohr_toBohr, AddMonoidHom.comp_apply, ← map_sum]
      congr 1
      exact (Finset.univ_sum_single (fun i ↦ ofBohr (f i))).symm
    rw [hsplit]
    have hsum : ∀ s : Finset ι,
        Continuous (fun f : ∀ i, Bohr (G i) ↦ ∑ i ∈ s, (χ.comp (singleHom i)) (ofBohr (f i))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using continuous_const
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_character (χ.comp (singleHom a))).comp (continuous_apply a)).add ih
    exact hsum Finset.univ

@[simp, grind =]
theorem piContinuousAddEquiv_apply {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (x : Bohr (∀ i, G i)) (i : ι) :
    piContinuousAddEquiv G x i = toBohr (ofBohr x i) := rfl

@[simp, grind =]
theorem piContinuousAddEquiv_symm_apply {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, AddCommGroup (G i)] (f : ∀ i, Bohr (G i)) :
    (piContinuousAddEquiv G).symm f = toBohr (fun i ↦ ofBohr (f i)) := rfl

end FiniteProducts

/-! ### Zero-Dimensionality of Bounded-Exponent Bohr Groups -/

section BoundedExponent

private lemma finite_nsmul_eq_zero_unitAddCircle {n : ℕ} (hn : 0 < n) :
    ({ u : UnitAddCircle | n • u = 0 }).Finite := by
  let f : Fin n → UnitAddCircle := fun k ↦ (((k : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle)
  refine (Set.finite_range f).subset fun u hu ↦ ?_
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective u
  change n • (r : UnitAddCircle) = 0 at hu
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, AddCircle.coe_eq_zero_iff] at hu
  rcases hu with ⟨m, hm⟩
  simp only [zsmul_eq_mul, mul_one] at hm
  have hnz : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr hn
  have hrem_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m hnz.ne'
  have hrem_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m hnz
  let rem : ℕ := (m % (n : ℤ)).toNat
  have hrem_cast : (rem : ℤ) = m % (n : ℤ) := Int.toNat_of_nonneg hrem_nonneg
  have hrem_lt_n : rem < n := by omega
  refine ⟨⟨rem, hrem_lt_n⟩, ?_⟩
  have hdiv : (m : ℝ) = (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) + (rem : ℝ) := by
    have hInt : m = (n : ℤ) * (m / (n : ℤ)) + (rem : ℤ) := by
      rw [hrem_cast, Int.mul_ediv_add_emod]
    exact_mod_cast hInt
  have hnr : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hr : r = (rem : ℝ) / (n : ℝ) + (m / (n : ℤ)) • (1 : ℝ) := by
    have hmul : (n : ℝ) * r = (n : ℝ) * ((rem : ℝ) / (n : ℝ) + (m / (n : ℤ)) • (1 : ℝ)) := by
      rw [← hm, hdiv, zsmul_eq_mul, mul_one, mul_add, mul_div_cancel₀ _ hnr, add_comm]
    exact mul_left_cancel₀ hnr hmul
  change (((rem : ℕ) : ℝ) / (n : ℝ) : UnitAddCircle) = (r : UnitAddCircle)
  rw [hr, AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]

private lemma isClopen_preimage_singleton_of_exponent {G : Type*} [AddCommGroup G]
    {n : ℕ} (hn : 0 < n) (hexp : ∀ x : G, n • x = 0) (χ : G →+ UnitAddCircle)
    (u : UnitAddCircle) :
    IsClopen ((fun x : Bohr G ↦ χ (ofBohr x)) ⁻¹' {u}) := by
  have hclosed : IsClosed ((fun x : Bohr G ↦ χ (ofBohr x)) ⁻¹' {u}) :=
    isClosed_singleton.preimage (continuous_character χ)
  have hT_fin : ({ v : UnitAddCircle | n • v = 0 }).Finite :=
    finite_nsmul_eq_zero_unitAddCircle hn
  have hcompl : ((fun x : Bohr G ↦ χ (ofBohr x)) ⁻¹' {u})ᶜ =
      (fun x : Bohr G ↦ χ (ofBohr x)) ⁻¹' ({ v : UnitAddCircle | n • v = 0 } \ {u}) := by
    ext x
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff,
      Set.mem_ofPred_eq]
    constructor
    · intro hne
      refine ⟨?_, hne⟩
      rw [← map_nsmul, hexp (ofBohr x), map_zero]
    · exact fun h ↦ h.2
  have hopen : IsOpen ((fun x : Bohr G ↦ χ (ofBohr x)) ⁻¹' {u}) := by
    rw [← isClosed_compl_iff, hcompl]
    exact (hT_fin.subset Set.sdiff_subset).isClosed.preimage (continuous_character χ)
  exact ⟨hclosed, hopen⟩

/-- **Zero-dimensionality of bounded-exponent Bohr groups**: if an abelian group $G$ has finite
exponent (there exists $n > 0$ with $n \cdot x = 0$ for all $x \in G$), then `Bohr G` has a basis
of clopen sets (`ZeroDimensionalSpace`). -/
theorem zeroDimensionalSpace_of_exponentExists {G : Type*} [AddCommGroup G]
    (h : ∃ n : ℕ, 0 < n ∧ ∀ x : G, n • x = 0) :
    ZeroDimensionalSpace (Bohr G) := by
  classical
  rcases h with ⟨n, hn, hexp⟩
  rw [zeroDimensionalSpace_iff_nhds_hasBasis_isClopen]
  refine fun x ↦ ⟨fun s ↦ ?_⟩
  constructor
  · intro hs
    rw [isInducing_evalChar.nhds_eq_comap, nhds_pi] at hs
    rcases mem_comap.mp hs with ⟨W, hW_nhds, hW_sub⟩
    rcases Filter.mem_pi.mp hW_nhds with ⟨I, hI_fin, t, ht_nhds, ht_sub⟩
    let F : Finset (G →+ UnitAddCircle) := hI_fin.toFinset
    let U : Set (Bohr G) := ⋂ χ ∈ F, (fun y : Bohr G ↦ χ (ofBohr y)) ⁻¹' {χ (ofBohr x)}
    refine ⟨U, ⟨?_, ?_⟩, ?_⟩
    · exact isClopen_biInter_finset fun χ _ ↦
        isClopen_preimage_singleton_of_exponent hn hexp χ (χ (ofBohr x))
    · simp [U]
    · intro y hy
      refine hW_sub (ht_sub fun χ hχI ↦ ?_)
      have hχF : χ ∈ F := hI_fin.mem_toFinset.mpr hχI
      have hyx : χ (ofBohr y) = χ (ofBohr x) := by
        simpa [U] using Set.mem_iInter₂.mp hy χ hχF
      change χ (ofBohr y) ∈ t χ
      rw [hyx]
      exact mem_of_mem_nhds (ht_nhds χ)
  · rintro ⟨U, ⟨hU_clopen, hxU⟩, hUs⟩
    exact Filter.mem_of_superset (hU_clopen.isOpen.mem_nhds hxU) hUs

/-- **Total separatedness of bounded-exponent Bohr groups**: if an abelian group $G$ has finite
exponent, then `Bohr G` is totally separated (`TotallySeparatedSpace`). -/
theorem totallySeparatedSpace_of_exponentExists {G : Type*} [AddCommGroup G]
    (h : ∃ n : ℕ, 0 < n ∧ ∀ x : G, n • x = 0) :
    TotallySeparatedSpace (Bohr G) := by
  have _ : ZeroDimensionalSpace (Bohr G) := zeroDimensionalSpace_of_exponentExists h
  exact inferInstance

end BoundedExponent

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `Bohr ℤ` is nontrivial. -/
theorem nontrivial_bohr_int : Nontrivial (Bohr ℤ) := inferInstance

/-- Positive witness: `Bohr ℤ` is precompact. -/
theorem isPrecompact_bohr_int : TopologicalAddGroup.IsPrecompact (Bohr ℤ) := inferInstance

/-- Negative witness: the Bohr topology on `ℤ` is strictly coarser than the discrete topology. -/
theorem not_discreteTopology_bohr_int : ¬ DiscreteTopology (Bohr ℤ) := by
  rw [discreteTopology_iff_finite]
  exact not_finite_iff_infinite.mpr inferInstance

/-- Positive witness: the Bohr topology on the finite group `ZMod 2` is discrete. -/
theorem discreteTopology_bohr_zmod_two : DiscreteTopology (Bohr (ZMod 2)) :=
  (discreteTopology_iff_finite (ZMod 2)).mpr inferInstance

/-- Positive witness: `ofBohr : Bohr UnitAddCircle → UnitAddCircle` is continuous because
`UnitAddCircle` is precompact Hausdorff. -/
theorem continuous_ofBohr_unitAddCircle : Continuous (ofBohr (G := UnitAddCircle)) :=
  continuous_ofBohr_of_isPrecompact

/-- Negative witness: `ofBohr : Bohr ℝ → ℝ` is not continuous for the Euclidean topology on `ℝ`,
because `Bohr ℝ` is precompact whereas `ℝ` is not. -/
theorem not_continuous_ofBohr_real : ¬ Continuous (ofBohr (G := ℝ)) := fun hcont ↦
  TopologicalAddGroup.not_isPrecompact_real <|
    (inferInstance : TopologicalAddGroup.IsPrecompact (Bohr ℝ)).of_surjective
      (f := ofBohr.toAddMonoidHom) hcont ofBohr.surjective

/-- Positive witness: `Bohr (ℕ → ZMod 2)` is zero-dimensional (bounded exponent `2`). -/
theorem zeroDimensionalSpace_bohr_nat_zmod_two :
    ZeroDimensionalSpace (Bohr (ℕ → ZMod 2)) :=
  zeroDimensionalSpace_of_exponentExists ⟨2, by norm_num, fun f ↦ by
    funext n
    change (2 : ℕ) • f n = 0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]⟩

/-- Positive witness: `Bohr (ℕ → ZMod 2)` is totally separated. -/
theorem totallySeparatedSpace_bohr_nat_zmod_two :
    TotallySeparatedSpace (Bohr (ℕ → ZMod 2)) :=
  totallySeparatedSpace_of_exponentExists ⟨2, by norm_num, fun f ↦ by
    funext n
    change (2 : ℕ) • f n = 0
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [nsmul_eq_mul, Nat.cast_ofNat, h2, zero_mul]⟩

/-- Negative witness: `Bohr (ℕ → ZMod 2)` is an infinite zero-dimensional Bohr group whose topology
is not discrete. -/
theorem not_discreteTopology_bohr_nat_zmod_two :
    ¬ DiscreteTopology (Bohr (ℕ → ZMod 2)) := by
  rw [discreteTopology_iff_finite]
  exact not_finite_iff_infinite.mpr inferInstance

end Witnesses

end Bohr

end
