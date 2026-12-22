module

public import PaperLib.Algebra.Band.Hyperring
public import PaperLib.Algebra.Band.Quotient
public import PaperLib.Algebra.Hyperstructure.KrasnerQuotient

import Mathlib.Algebra.BigOperators.Fin

/-!
# Krasner Quotient Comparison for Ring Bands

Establishes the canonical band isomorphism `QuotientBand R U ≃ᵇ HyperringBand (KrasnerQuotient U)`
identifying the unit-subgroup quotient band $R / U$ of a commutative ring `R` modulo
`U : Subgroup Rˣ` with the hyperring band $B_{R / U}$ of Krasner's quotient hyperring
`KrasnerQuotient U`:

1. **Finite-tuple hypersums and unital morphisms (`namespace KrasnerQuotient`)**:
   `KrasnerQuotient.mem_haddList_ofFn_mk_iff`, `KrasnerQuotient.zero_mem_haddList_ofFn_mk_iff`,
   `KrasnerQuotient.mkUnitalInclHom`, `KrasnerQuotient.mapUnitalInclHom`, and
   `KrasnerQuotient.transitionUnitalInclHom`.
2. **Comparison isomorphism and naturality (`Band.quotientBandEquivKrasnerQuotient`)**:
   explicit isomorphism `QuotientBand R U ≃ᵇ HyperringBand (KrasnerQuotient U)`, formal-sum and
   null-family characterizations, and compatibility with quotient projections, subgroup transitions
   `V ≤ U`, ring homomorphisms `Band.ofRingHom f`, and the trivial subgroup `⊥`.
3. **Concrete realizations on `ℤ / ℤˣ` and fields `K / Kˣ`**:
   `Band.quotientIntTopEquivNatSignHyper`, positive/negative nullity checks on `ℤ / ℤˣ`,
   the universal null-reflection criterion `KrasnerBand.map_mem_nullSet_iff`, and field
   specializations identifying `QuotientBand K (⊤ : Subgroup Kˣ)` with `KrasnerBand` iff
   `∃ x : K, x ≠ 0 ∧ x ≠ 1`.

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

universe u v w

open scoped Band

public section

/-! ### Section 1: Finite-Tuple Hypersums and Functoriality on `KrasnerQuotient` -/

namespace KrasnerQuotient

section HaddListTuple
variable {A : Type u} [Ring A]

/-- Membership of a coset `mk U z` in a `Fin r`-indexed finite-list hypersum in
`KrasnerQuotient U`: `mk U z ∈ haddList (List.ofFn fun i ↦ mk U (a i))` holds if and only if `z`
can be written as a right `U`-unit linear combination `∑ i, a i * u i` in `A`. -/
theorem mem_haddList_ofFn_mk_iff {U : Subgroup Aˣ} :
    ∀ {r : ℕ} (a : Fin r → A) {z : A},
      mk U z ∈ haddList (List.ofFn fun i ↦ mk U (a i)) ↔
        ∃ u : Fin r → Aˣ, (∀ i, u i ∈ U) ∧ z = ∑ i, a i * (u i : A)
  | 0, a, z => by
      simp only [List.ofFn_zero, haddList_nil, Set.mem_singleton_iff, mk_eq_zero_iff,
        Finset.univ_eq_empty, Finset.sum_empty]
      exact ⟨fun hz ↦ ⟨Fin.elim0, fun i ↦ i.elim0, hz⟩, fun ⟨_, _, hz⟩ ↦ hz⟩
  | r + 1, a, z => by
      rw [List.ofFn_succ, Polygroup.haddList_cons, mem_haddLeft_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨q, hq, hzq⟩
        obtain ⟨w, rfl⟩ := mk_surjective U q
        obtain ⟨u', hu', rfl⟩ := (mem_haddList_ofFn_mk_iff (fun i : Fin r ↦ a i.succ)).mp hq
        rcases mem_hadd_mk_iff.mp hzq with ⟨u₀, hu₀, v, hv, rfl⟩
        refine ⟨Fin.cons u₀ fun i ↦ u' i * v,
          Fin.forall_fin_succ.mpr ⟨hu₀, fun i ↦ U.mul_mem (hu' i) hv⟩, ?_⟩
        rw [Fin.sum_univ_succ, Fin.cons_zero]
        simp_rw [Fin.cons_succ, Units.val_mul, ← mul_assoc]
        rw [← Finset.sum_mul]
      · rintro ⟨u, hu, rfl⟩
        rw [Fin.sum_univ_succ]
        let w : A := ∑ i : Fin r, a i.succ * (u i.succ : A)
        have hw : mk U w ∈ haddList (List.ofFn fun i : Fin r ↦ mk U (a i.succ)) :=
          (mem_haddList_ofFn_mk_iff (fun i : Fin r ↦ a i.succ)).mpr
            ⟨fun i ↦ u i.succ, fun i ↦ hu i.succ, rfl⟩
        refine ⟨mk U w, hw, mem_hadd_mk_iff.mpr ⟨u 0, hu 0, 1, U.one_mem, ?_⟩⟩
        simp [w]

/-- Zero-membership formula for `Fin r`-indexed finite-list hypersums in `KrasnerQuotient U`:
`0 ∈ haddList (List.ofFn fun i ↦ mk U (a i))` if and only if there exist units `u i ∈ U` such
that `∑ i, a i * u i = 0` in `A`. -/
theorem zero_mem_haddList_ofFn_mk_iff {U : Subgroup Aˣ} {r : ℕ} (a : Fin r → A) :
    (0 : KrasnerQuotient U) ∈ haddList (List.ofFn fun i ↦ mk U (a i)) ↔
      ∃ u : Fin r → Aˣ, (∀ i, u i ∈ U) ∧ ∑ i, a i * (u i : A) = 0 := by
  rw [← mk_zero U, mem_haddList_ofFn_mk_iff]
  simp only [eq_comm (a := (0 : A))]

end HaddListTuple

section UnitalMorphisms
variable {A : Type u} {B : Type v} {C : Type w} [Ring A] [Ring B] [Ring C]

/-- Canonical surjective unital Krasner inclusion homomorphism from `DiscreteHyper A` onto
`KrasnerQuotient N` for a normal-coset unit subgroup `N ≤ Aˣ`. -/
def mkUnitalInclHom (N : Subgroup Aˣ) [IsNormalUnitSubgroup N] :
    UnitalKrasnerInclHom (DiscreteHyper A) (KrasnerQuotient N) where
  toKrasnerInclHom := mkInclHom N
  map_one' := mkInclHom_one N

/-- Definitional unfolding of `KrasnerQuotient.mkUnitalInclHom`. -/
lemma mkUnitalInclHom_def (N : Subgroup Aˣ) [IsNormalUnitSubgroup N] :
    mkUnitalInclHom N = ⟨mkInclHom N, mkInclHom_one N⟩ := by rfl

/-- Evaluation of `KrasnerQuotient.mkUnitalInclHom N` on a wrapped element. -/
@[simp, grind =] lemma mkUnitalInclHom_apply (N : Subgroup Aˣ) [IsNormalUnitSubgroup N]
    (x : DiscreteHyper A) : mkUnitalInclHom N x = mk N x.val := by rfl

/-- Underlying `KrasnerInclHom` of `KrasnerQuotient.mkUnitalInclHom N`. -/
@[simp] lemma toKrasnerInclHom_mkUnitalInclHom (N : Subgroup Aˣ) [IsNormalUnitSubgroup N] :
    (mkUnitalInclHom N).toKrasnerInclHom = mkInclHom N := by rfl

/-- Functorial unital Krasner inclusion homomorphism `KrasnerQuotient U → KrasnerQuotient V`
induced by a ring homomorphism `f : A →+* B` mapping `U` into `V` on unit groups. -/
def mapUnitalInclHom {U : Subgroup Aˣ} {V : Subgroup Bˣ}
    [IsNormalUnitSubgroup U] [IsNormalUnitSubgroup V]
    (f : A →+* B) (hUV : ∀ u ∈ U, Units.map f.toMonoidHom u ∈ V) :
    UnitalKrasnerInclHom (KrasnerQuotient U) (KrasnerQuotient V) where
  toFun := Quotient.lift (fun a : A ↦ mk V (f a)) fun a₁ a₂ hab ↦ by
    rcases mk_eq_mk_iff.mp (Quotient.sound hab) with ⟨u, hu, rfl⟩
    rw [map_mul]
    exact (mk_mul_unit_of_mem (hUV u hu) (f a₁)).symm
  map_zero' := by change mk V (f 0) = 0; rw [map_zero, mk_zero]
  map_one' := by change mk V (f 1) = 1; rw [map_one, mk_one]
  map_mul' := KrasnerQuotient.ind₂ fun x y ↦ by
    rw [mk_mul]
    change mk V (f (x * y)) = mk V (f x) * mk V (f y)
    rw [map_mul, mk_mul]
  image_hadd_subset' := KrasnerQuotient.ind₂ fun x y ↦ by
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨z, rfl⟩ := mk_surjective U q
    rcases mem_hadd_mk_iff.mp hq with ⟨u, hu, v, hv, rfl⟩
    change mk V (f (x * (u : A) + y * (v : A))) ∈ HyperAdd.hadd (mk V (f x)) (mk V (f y))
    rw [map_add, map_mul, map_mul]
    exact mem_hadd_mk_iff.mpr
      ⟨Units.map f.toMonoidHom u, hUV u hu, Units.map f.toMonoidHom v, hUV v hv, rfl⟩

/-- Evaluation of `KrasnerQuotient.mapUnitalInclHom` on a coset class. -/
@[simp, grind =] lemma mapUnitalInclHom_mk {U : Subgroup Aˣ} {V : Subgroup Bˣ}
    [IsNormalUnitSubgroup U] [IsNormalUnitSubgroup V]
    (f : A →+* B) (hUV : ∀ u ∈ U, Units.map f.toMonoidHom u ∈ V) (a : A) :
    mapUnitalInclHom f hUV (mk U a) = mk V (f a) := by rfl

/-- `KrasnerQuotient.mapUnitalInclHom` sends the identity ring homomorphism on `A` to the identity
unital Krasner inclusion homomorphism on `KrasnerQuotient U`. -/
@[simp] theorem mapUnitalInclHom_id (U : Subgroup Aˣ) [IsNormalUnitSubgroup U]
    (h : ∀ u ∈ U, Units.map (RingHom.id A).toMonoidHom u ∈ U := fun u hu ↦
      (Units.ext rfl : Units.map (RingHom.id A).toMonoidHom u = u).symm ▸ hu) :
    mapUnitalInclHom (RingHom.id A) h = UnitalKrasnerInclHom.id (KrasnerQuotient U) :=
  DFunLike.ext _ _ <| KrasnerQuotient.ind fun _ ↦ by simp

/-- Functoriality of `KrasnerQuotient.mapUnitalInclHom` under composition of ring homomorphisms. -/
theorem mapUnitalInclHom_comp {U : Subgroup Aˣ} {V : Subgroup Bˣ} {W : Subgroup Cˣ}
    [IsNormalUnitSubgroup U] [IsNormalUnitSubgroup V] [IsNormalUnitSubgroup W]
    (g : B →+* C) (f : A →+* B)
    (hVW : ∀ v ∈ V, Units.map g.toMonoidHom v ∈ W)
    (hUV : ∀ u ∈ U, Units.map f.toMonoidHom u ∈ V) :
    (mapUnitalInclHom g hVW).comp (mapUnitalInclHom f hUV) =
      mapUnitalInclHom (g.comp f) (fun u hu ↦ by
        have hgf : Units.map (g.comp f).toMonoidHom u =
            Units.map g.toMonoidHom (Units.map f.toMonoidHom u) := Units.ext rfl
        rw [hgf]; exact hVW _ (hUV u hu)) :=
  DFunLike.ext _ _ <| KrasnerQuotient.ind fun _ ↦ by simp

/-- Canonical transition unital Krasner inclusion homomorphism
`KrasnerQuotient V → KrasnerQuotient U` induced by an inclusion of unit subgroups `V ≤ U`. -/
def transitionUnitalInclHom {V U : Subgroup Aˣ}
    [IsNormalUnitSubgroup V] [IsNormalUnitSubgroup U] (hVU : V ≤ U) :
    UnitalKrasnerInclHom (KrasnerQuotient V) (KrasnerQuotient U) :=
  mapUnitalInclHom (RingHom.id A) fun u hu ↦
    (Units.ext rfl : Units.map (RingHom.id A).toMonoidHom u = u).symm ▸ hVU hu

/-- Definitional unfolding of `KrasnerQuotient.transitionUnitalInclHom`. -/
lemma transitionUnitalInclHom_def {V U : Subgroup Aˣ}
    [IsNormalUnitSubgroup V] [IsNormalUnitSubgroup U] (hVU : V ≤ U) :
    transitionUnitalInclHom hVU =
      mapUnitalInclHom (RingHom.id A) (fun u hu ↦
        (Units.ext rfl : Units.map (RingHom.id A).toMonoidHom u = u).symm ▸ hVU hu) := by rfl

/-- Evaluation of `KrasnerQuotient.transitionUnitalInclHom` on a coset class. -/
@[simp, grind =] lemma transitionUnitalInclHom_mk {V U : Subgroup Aˣ}
    [IsNormalUnitSubgroup V] [IsNormalUnitSubgroup U] (hVU : V ≤ U) (a : A) :
    transitionUnitalInclHom hVU (mk V a) = mk U a := by rfl

/-- The self-transition morphism on `KrasnerQuotient U` is the identity unital inclusion
homomorphism. -/
@[simp] theorem transitionUnitalInclHom_refl (U : Subgroup Aˣ) [IsNormalUnitSubgroup U]
    (hUU : U ≤ U := le_refl U) :
    transitionUnitalInclHom hUU = UnitalKrasnerInclHom.id (KrasnerQuotient U) :=
  DFunLike.ext _ _ <| KrasnerQuotient.ind fun _ ↦ by simp

/-- Functorial composition law for `KrasnerQuotient.transitionUnitalInclHom` along `V ≤ U ≤ W`. -/
theorem transitionUnitalInclHom_comp {V U W : Subgroup Aˣ}
    [IsNormalUnitSubgroup V] [IsNormalUnitSubgroup U] [IsNormalUnitSubgroup W]
    (hUW : U ≤ W) (hVU : V ≤ U) :
    (transitionUnitalInclHom hUW).comp (transitionUnitalInclHom hVU) =
      transitionUnitalInclHom (hVU.trans hUW) :=
  DFunLike.ext _ _ <| KrasnerQuotient.ind fun _ ↦ by simp

end UnitalMorphisms

end KrasnerQuotient

/-! ### Section 2: Canonical Isomorphism `R / U ≃ᵇ B_{R / U}` and Naturality -/

namespace Band

section KrasnerQuotientComparison
variable {R : Type u} [CommRing R]

/-- Finite formal null relations in `QuotientBand R U`:
`∑ i, PointedFormalSum.of (QuotientBand.mk U (a i))` lies in `Band.nullIdeal (QuotientBand R U)`
if and only if there exist units `u i ∈ U` such that `∑ i, a i * u i = 0` in `R`. -/
theorem sum_of_quotientBand_mk_mem_nullIdeal_iff (U : Subgroup Rˣ) {r : ℕ} (a : Fin r → R) :
    (∑ i, PointedFormalSum.of (QuotientBand.mk U (a i))) ∈ Band.nullIdeal (QuotientBand R U) ↔
      ∃ u : Fin r → Rˣ, (∀ i, u i ∈ U) ∧ ∑ i, a i * (u i : R) = 0 := by
  simp only [QuotientBand.sum_of_mk_mem_nullIdeal_iff, Band.sum_of_mem_nullIdeal_ofCommRing_iff]

/-- Finite null families in `QuotientBand R U`: `(QuotientBand.mk U (a i))_{i}` is a null family
if and only if there exist units `u i ∈ U` such that `∑ i, a i * u i = 0` in `R`. -/
theorem isNullFamily_quotientBand_mk_iff (U : Subgroup Rˣ) {r : ℕ} (a : Fin r → R) :
    Band.IsNullFamily Finset.univ (fun i ↦ QuotientBand.mk U (a i)) ↔
      ∃ u : Fin r → Rˣ, (∀ i, u i ∈ U) ∧ ∑ i, a i * (u i : R) = 0 := by
  rw [← Band.sum_of_mem_nullIdeal_iff, sum_of_quotientBand_mk_mem_nullIdeal_iff]

/-- Canonical band isomorphism identifying the unit-subgroup quotient band `QuotientBand R U`
($R / U$) of a commutative ring `R` with the band `HyperringBand (KrasnerQuotient U)` ($B_{R / U}$)
associated with Krasner's multiplicative quotient hyperring `KrasnerQuotient U`. -/
noncomputable def quotientBandEquivKrasnerQuotient (U : Subgroup Rˣ) :
    QuotientBand R U ≃ᵇ HyperringBand (KrasnerQuotient U) :=
  let proj : R →ᵇ HyperringBand (KrasnerQuotient U) :=
    (HyperringBand.mapHom (KrasnerQuotient.mkUnitalInclHom U)).comp
      HyperringBand.discreteEquivCommRing.symm.toBandHom
  have hproj_apply : ∀ x : R, proj x = HyperringBand.of (KrasnerQuotient.mk U x) := fun x ↦ by
    simp [proj]
  have hproj : ∀ w ∈ U, proj (w : R) = 1 := fun w hw ↦ by
    rw [hproj_apply, ← one_mul (w : R), KrasnerQuotient.mk_mul_unit_of_mem hw 1,
      KrasnerQuotient.mk_one, HyperringBand.of_one]
  let fwd : QuotientBand R U →ᵇ HyperringBand (KrasnerQuotient U) :=
    QuotientBand.lift U proj hproj
  let bwdFun : HyperringBand (KrasnerQuotient U) → QuotientBand R U :=
    fun y ↦ Quotient.lift
      (fun r : R ↦ QuotientBand.mk U r)
      (fun a _ hab ↦ by
        rcases KrasnerQuotient.mk_eq_mk_iff.mp (Quotient.sound hab) with ⟨u, hu, rfl⟩
        rw [QuotientBand.mk_mul_unit_of_mem hu])
      y.val
  let me : QuotientBand R U ≃* HyperringBand (KrasnerQuotient U) :=
    { toFun := fwd
      invFun := bwdFun
      left_inv := QuotientBand.ind fun a ↦ by
        simp [fwd, hproj_apply, bwdFun]
        rfl
      right_inv := fun y ↦ by
        cases y with | mk q =>
          refine KrasnerQuotient.ind (fun a ↦ ?_) q
          have hb : bwdFun (HyperringBand.of (KrasnerQuotient.mk U a)) = QuotientBand.mk U a := rfl
          change fwd (bwdFun (HyperringBand.of (KrasnerQuotient.mk U a))) =
            HyperringBand.of (KrasnerQuotient.mk U a)
          rw [hb]
          simp [fwd, hproj_apply]
      map_mul' := map_mul fwd }
  BandEquiv.ofNullIdeal me fun s ↦ by
    obtain ⟨r, q, _, rfl⟩ := PointedFormalSum.exists_fin_sum_of_nonzero s
    let a : Fin r → R := fun i ↦ (QuotientBand.mk_surjective U (q i)).choose
    have hqa : ∀ i : Fin r, q i = QuotientBand.mk U (a i) := fun i ↦
      (QuotientBand.mk_surjective U (q i)).choose_spec.symm
    simp_rw [hqa]
    have hmap : PointedFormalSum.map (me : QuotientBand R U →*₀ _)
        (∑ i, PointedFormalSum.of (QuotientBand.mk U (a i))) =
        ∑ i, PointedFormalSum.of (HyperringBand.of (KrasnerQuotient.mk U (a i))) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PointedFormalSum.map_of]
      change PointedFormalSum.of (fwd (QuotientBand.mk U (a i))) = _
      rw [QuotientBand.lift_mk, hproj_apply]
    rw [hmap, HyperringBand.fin_sum_of_mem_nullIdeal_iff,
      KrasnerQuotient.zero_mem_haddList_ofFn_mk_iff, sum_of_quotientBand_mk_mem_nullIdeal_iff]

/-- Forward evaluation of `Band.quotientBandEquivKrasnerQuotient U` on an orbit class. -/
@[simp, grind =] theorem quotientBandEquivKrasnerQuotient_mk (U : Subgroup Rˣ) (x : R) :
    quotientBandEquivKrasnerQuotient U (QuotientBand.mk U x) =
      HyperringBand.of (KrasnerQuotient.mk U x) := by
  dsimp only [quotientBandEquivKrasnerQuotient]
  rw [BandEquiv.ofNullIdeal_apply]
  change QuotientBand.lift U _ _ (QuotientBand.mk U x) = _
  rw [QuotientBand.lift_mk]
  simp

/-- Inverse evaluation of `Band.quotientBandEquivKrasnerQuotient U` on a Krasner coset class. -/
@[simp, grind =] theorem quotientBandEquivKrasnerQuotient_symm_of_mk (U : Subgroup Rˣ) (x : R) :
    (quotientBandEquivKrasnerQuotient U).symm (HyperringBand.of (KrasnerQuotient.mk U x)) =
      QuotientBand.mk U x := by
  rw [← quotientBandEquivKrasnerQuotient_mk U x, BandEquiv.symm_apply_apply]

/-- Naturality of `Band.quotientBandEquivKrasnerQuotient` with respect to quotient projections
`QuotientBand.mkBandHom` and `KrasnerQuotient.mkUnitalInclHom`. -/
theorem quotientBandEquivKrasnerQuotient_comp_mkBandHom (U : Subgroup Rˣ) :
    (quotientBandEquivKrasnerQuotient U).toBandHom.comp (QuotientBand.mkBandHom U) =
      (HyperringBand.mapHom (KrasnerQuotient.mkUnitalInclHom U)).comp
        HyperringBand.discreteEquivCommRing.symm.toBandHom := by
  ext x; simp

/-- Naturality of `Band.quotientBandEquivKrasnerQuotient` with respect to
`KrasnerQuotient.mkInclHom` on `DiscreteHyper R`. -/
theorem val_quotientBandEquivKrasnerQuotient_mkBandHom (U : Subgroup Rˣ) (x : DiscreteHyper R) :
    (quotientBandEquivKrasnerQuotient U
      (QuotientBand.mkBandHom U
        (HyperringBand.discreteEquivCommRing (HyperringBand.of x)))).val =
      KrasnerQuotient.mkInclHom U x := by
  simp [HyperringBand.discreteEquivCommRing_apply]

/-- Naturality of `Band.quotientBandEquivKrasnerQuotient` with respect to subgroup-inclusion
transition morphisms `V ≤ U`. -/
theorem quotientBandEquivKrasnerQuotient_naturality_transition
    {V U : Subgroup Rˣ} (hVU : V ≤ U) :
    (HyperringBand.mapHom (KrasnerQuotient.transitionUnitalInclHom hVU)).comp
        (quotientBandEquivKrasnerQuotient V).toBandHom =
      (quotientBandEquivKrasnerQuotient U).toBandHom.comp (QuotientBand.transition hVU) :=
  QuotientBand.hom_ext fun a ↦ by simp

/-- Pointwise form of subgroup-transition naturality for
`Band.quotientBandEquivKrasnerQuotient`. -/
theorem quotientBandEquivKrasnerQuotient_transition_apply {V U : Subgroup Rˣ} (hVU : V ≤ U)
    (q : QuotientBand R V) :
    quotientBandEquivKrasnerQuotient U (QuotientBand.transition hVU q) =
      HyperringBand.mapHom (KrasnerQuotient.transitionUnitalInclHom hVU)
        (quotientBandEquivKrasnerQuotient V q) :=
  (DFunLike.congr_fun (quotientBandEquivKrasnerQuotient_naturality_transition hVU) q).symm

/-- Naturality of `Band.quotientBandEquivKrasnerQuotient` with respect to ring homomorphisms
`f : R →+* S` mapping `U` into `V` (`QuotientBand.map` ↔ `KrasnerQuotient.mapUnitalInclHom`). -/
theorem quotientBandEquivKrasnerQuotient_naturality_map {S : Type v} [CommRing S]
    {U : Subgroup Rˣ} {V : Subgroup Sˣ} (f : R →+* S)
    (hUV : ∀ u ∈ U, Units.map f.toMonoidHom u ∈ V) :
    (HyperringBand.mapHom (KrasnerQuotient.mapUnitalInclHom f hUV)).comp
        (quotientBandEquivKrasnerQuotient U).toBandHom =
      (quotientBandEquivKrasnerQuotient V).toBandHom.comp
        (QuotientBand.map (Band.ofRingHom f) (fun u hu ↦ by
          have heq : (Band.ofRingHom f).unitsMap u = Units.map f.toMonoidHom u :=
            Units.ext (Band.ofRingHom_apply f _)
          rw [heq]; exact hUV u hu)) :=
  QuotientBand.hom_ext fun a ↦ by simp

/-- Pointwise form of ring-homomorphism naturality for
`Band.quotientBandEquivKrasnerQuotient`. -/
theorem quotientBandEquivKrasnerQuotient_map_apply {S : Type v} [CommRing S]
    {U : Subgroup Rˣ} {V : Subgroup Sˣ} (f : R →+* S)
    (hUV : ∀ u ∈ U, Units.map f.toMonoidHom u ∈ V) (q : QuotientBand R U) :
    quotientBandEquivKrasnerQuotient V
        (QuotientBand.map (Band.ofRingHom f) (fun u hu ↦ by
          have heq : (Band.ofRingHom f).unitsMap u = Units.map f.toMonoidHom u :=
            Units.ext (Band.ofRingHom_apply f _)
          rw [heq]; exact hUV u hu) q) =
      HyperringBand.mapHom (KrasnerQuotient.mapUnitalInclHom f hUV)
        (quotientBandEquivKrasnerQuotient U q) :=
  (DFunLike.congr_fun (quotientBandEquivKrasnerQuotient_naturality_map f hUV) q).symm

/-- Compatibility of `Band.quotientBandEquivKrasnerQuotient` at the trivial unit subgroup
`⊥ : Subgroup Rˣ` with `QuotientBand.botEquiv`, `KrasnerQuotient.botKrasnerEquiv`, and
`HyperringBand.discreteEquivCommRing`. -/
theorem quotientBandEquivKrasnerQuotient_bot_comp :
    ((QuotientBand.botEquiv R).trans
        (quotientBandEquivKrasnerQuotient (⊥ : Subgroup Rˣ))).trans
      ((HyperringBand.mapEquiv (KrasnerQuotient.botKrasnerEquiv R)).trans
        HyperringBand.discreteEquivCommRing) =
      BandEquiv.refl R := by
  ext x; simp

end KrasnerQuotientComparison

/-! ### Section 3: Concrete Specializations on `ℤ / ℤˣ` and Fields `K / Kˣ` -/

section IntSignQuotient

/-- Canonical band isomorphism identifying `QuotientBand ℤ (⊤ : Subgroup ℤˣ)` with the band
`HyperringBand NatSignHyper` of the sign-quotient Krasner hyperring `ℤ / ℤˣ ≃ ℕ`. -/
noncomputable def quotientIntTopEquivNatSignHyper :
    QuotientBand ℤ (⊤ : Subgroup ℤˣ) ≃ᵇ HyperringBand NatSignHyper :=
  (quotientBandEquivKrasnerQuotient (⊤ : Subgroup ℤˣ)).trans
    (HyperringBand.mapEquiv krasnerQuotientIntTopEquivNat)

/-- Definitional unfolding of `Band.quotientIntTopEquivNatSignHyper`. -/
lemma quotientIntTopEquivNatSignHyper_def :
    quotientIntTopEquivNatSignHyper =
      (quotientBandEquivKrasnerQuotient (⊤ : Subgroup ℤˣ)).trans
        (HyperringBand.mapEquiv krasnerQuotientIntTopEquivNat) := by rfl

/-- Forward evaluation of `Band.quotientIntTopEquivNatSignHyper` on an orbit class. -/
@[simp, grind =] theorem quotientIntTopEquivNatSignHyper_mk (z : ℤ) :
    quotientIntTopEquivNatSignHyper (QuotientBand.mk (⊤ : Subgroup ℤˣ) z) =
      HyperringBand.of ⟨z.natAbs⟩ := by
  rw [quotientIntTopEquivNatSignHyper_def, BandEquiv.trans_apply,
    quotientBandEquivKrasnerQuotient_mk, HyperringBand.mapEquiv_of,
    krasnerQuotientIntTopEquivNat_mk]

/-- Inverse evaluation of `Band.quotientIntTopEquivNatSignHyper` on `NatSignHyper`. -/
@[simp, grind =] theorem quotientIntTopEquivNatSignHyper_symm_of (x : NatSignHyper) :
    quotientIntTopEquivNatSignHyper.symm (HyperringBand.of x) =
      QuotientBand.mk (⊤ : Subgroup ℤˣ) (x.val : ℤ) := by
  rw [quotientIntTopEquivNatSignHyper_def, BandEquiv.symm_trans, BandEquiv.trans_apply,
    HyperringBand.mapEquiv_symm, HyperringBand.mapEquiv_of,
    krasnerQuotientIntTopEquivNat_symm_apply, quotientBandEquivKrasnerQuotient_symm_of_mk]

/-- Positive sanity check on `ℤ / ℤˣ`: in `QuotientBand ℤ (⊤ : Subgroup ℤˣ)`, the multiset
`{1, 1, Band.addInv (QuotientBand.mk ⊤ 2)}` is null (`2 ∈ 1 ⊞ 1`). -/
theorem pair_one_addInv_two_mem_intTop_nullSet :
    ({1, 1, Band.addInv (QuotientBand.mk (⊤ : Subgroup ℤˣ) (2 : ℤ))} :
        Multiset (QuotientBand ℤ (⊤ : Subgroup ℤˣ))) ∈
      Band.nullSet := by
  rw [← Band.multiset_sum_map_of_mem_nullIdeal_iff]
  have hsum : (∑ i : Fin 3, PointedFormalSum.of (QuotientBand.mk (⊤ : Subgroup ℤˣ)
      (![1, 1, -2] i))) ∈ Band.nullIdeal (QuotientBand ℤ (⊤ : Subgroup ℤˣ)) := by
    rw [sum_of_quotientBand_mk_mem_nullIdeal_iff]
    refine ⟨fun _ ↦ 1, fun _ ↦ Subgroup.mem_top 1, ?_⟩
    rw [Fin.sum_univ_three]
    decide
  rw [Fin.sum_univ_three] at hsum
  simpa [Multiset.insert_eq_cons, QuotientBand.addInv_mk,
    Band.addInv_ofCommRing, QuotientBand.mk_one, add_assoc] using hsum

/-- Positive sanity check on `ℤ / ℤˣ`: in `QuotientBand ℤ (⊤ : Subgroup ℤˣ)`, the multiset
`{1, 1, Band.addInv 0}` is null (`0 ∈ 1 ⊞ 1`, witnessed by `1 * 1 + 1 * (-1) + 0 * 1 = 0`). -/
theorem pair_one_addInv_zero_mem_intTop_nullSet :
    ({1, 1, Band.addInv (0 : QuotientBand ℤ (⊤ : Subgroup ℤˣ))} :
        Multiset (QuotientBand ℤ (⊤ : Subgroup ℤˣ))) ∈
      Band.nullSet := by
  have heps : Band.eps (QuotientBand ℤ (⊤ : Subgroup ℤˣ)) = 1 := by
    rw [QuotientBand.eps_eq, eps_ofCommRing]
    exact QuotientBand.mk_unit_of_mem (u := (-1 : ℤˣ)) (Subgroup.mem_top _)
  have hperm :
      ({1, 1, (0 : QuotientBand ℤ (⊤ : Subgroup ℤˣ))} : Multiset _) =
        (0 : QuotientBand ℤ (⊤ : Subgroup ℤˣ)) ::ₘ
          ({1, Band.eps (QuotientBand ℤ (⊤ : Subgroup ℤˣ))} : Multiset _) := by
    rw [heps]
    change (1 ::ₘ 1 ::ₘ (0 ::ₘ 0) : Multiset _) = 0 ::ₘ 1 ::ₘ (1 ::ₘ 0)
    rw [congrArg (1 ::ₘ ·) (Multiset.cons_swap 1 0 0), Multiset.cons_swap]
  rw [Band.addInv_eq_eps_mul, mul_zero, hperm, Band.zero_cons_mem_nullSet]
  exact Band.one_add_eps_mem_nullSet

/-- Negative sanity check on `ℤ / ℤˣ`: in `QuotientBand ℤ (⊤ : Subgroup ℤˣ)`, the multiset
`{1, 1, Band.addInv (QuotientBand.mk ⊤ 3)}` is not null (`3 ∉ 1 ⊞ 1 = {2, 0}`). -/
theorem pair_one_addInv_three_notMem_intTop_nullSet :
    ({1, 1, Band.addInv (QuotientBand.mk (⊤ : Subgroup ℤˣ) (3 : ℤ))} :
        Multiset (QuotientBand ℤ (⊤ : Subgroup ℤˣ))) ∉
      Band.nullSet := by
  intro h
  rw [← Band.multiset_sum_map_of_mem_nullIdeal_iff] at h
  have hsum : (∑ i : Fin 3, PointedFormalSum.of (QuotientBand.mk (⊤ : Subgroup ℤˣ)
      (![(1 : ℤ), 1, -3] i))) ∈ Band.nullIdeal (QuotientBand ℤ (⊤ : Subgroup ℤˣ)) := by
    rw [Fin.sum_univ_three]
    simpa [Multiset.insert_eq_cons, QuotientBand.addInv_mk,
      Band.addInv_ofCommRing, QuotientBand.mk_one, add_assoc] using h
  rcases (sum_of_quotientBand_mk_mem_nullIdeal_iff (⊤ : Subgroup ℤˣ)
      (![(1 : ℤ), 1, -3])).mp hsum with ⟨u, _, hu⟩
  rw [Fin.sum_univ_three] at hu
  rcases Int.units_eq_one_or (u 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (u 1) with h1 | h1 <;>
    rcases Int.units_eq_one_or (u 2) with h2 | h2 <;>
    simp [h0, h1, h2] at hu

end IntSignQuotient

end Band

namespace KrasnerBand

private lemma replicate_one_mem_nullSet_iff {B : Type*} [Band B] [Nontrivial B]
    (heps : Band.eps B = 1) (h3 : ({(1 : B), 1, 1} : Multiset B) ∈ Band.nullSet) :
    ∀ r : ℕ, Multiset.replicate r (1 : B) ∈ Band.nullSet ↔ r = 0 ∨ 2 ≤ r
  | 0 => by simp
  | 1 => by
      simp only [Multiset.replicate_one, Band.singleton_mem_nullSet_iff, one_ne_zero,
        Nat.not_ofNat_le_one, or_self]
  | 2 => by
      simp only [Nat.reduceEqDiff, le_refl, or_true, iff_true]
      simpa [Multiset.replicate_succ, Multiset.insert_eq_cons, heps] using
        (Band.one_add_eps_mem_nullSet (B := B))
  | 3 => by
      have h3' : Multiset.replicate 3 (1 : B) ∈ Band.nullSet := by
        simpa [Multiset.replicate_succ, Multiset.insert_eq_cons] using h3
      exact ⟨fun _ ↦ Or.inr (by decide), fun _ ↦ h3'⟩
  | r + 4 => by
      have hrec : Multiset.replicate (r + 2) (1 : B) ∈ Band.nullSet :=
        (replicate_one_mem_nullSet_iff heps h3 (r + 2)).mpr (Or.inr (Nat.le_add_left 2 r))
      have h2 : Multiset.replicate 2 (1 : B) ∈ Band.nullSet :=
        (replicate_one_mem_nullSet_iff heps h3 2).mpr (Or.inr le_rfl)
      have hsplit : Multiset.replicate (r + 4) (1 : B) =
          Multiset.replicate (r + 2) 1 + Multiset.replicate 2 1 := by
        rw [← Multiset.replicate_add]
      simp only [hsplit, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        show 2 ≤ r + 4 by omega, or_true, iff_true]
      exact Band.add_mem_nullSet _ _ hrec h2

private lemma triple_one_mem_nullSet :
    ({(1 : KrasnerBand), 1, 1} : Multiset KrasnerBand) ∈ Band.nullSet := by
  change (Multiset.filter (· = 1) ({(1 : KrasnerBand), 1, 1} : Multiset KrasnerBand)).card ≠ 1
  decide

/-- Universal null-preservation/reflection criterion out of `KrasnerBand`: into any nontrivial band
`B` satisfying `Band.eps B = 1` and `{1, 1, 1} ∈ Band.nullSet`, every pointed multiplicative
morphism `φ : KrasnerBand →*₀ B` preserves and reflects `Band.nullSet`. -/
theorem map_mem_nullSet_iff {B : Type*} [Band B] [Nontrivial B]
    (heps : Band.eps B = 1) (h3 : ({(1 : B), 1, 1} : Multiset B) ∈ Band.nullSet)
    (φ : KrasnerBand →*₀ B) {m : Multiset KrasnerBand} :
    m.map φ ∈ Band.nullSet ↔ m ∈ Band.nullSet := by
  classical
  have hφ0 : ∀ x : KrasnerBand, φ x = 0 ↔ x = 0 := fun x ↦ by
    cases x
    · simp [zero_eq]
    · simp [one_eq, one_ne_zero]
  have hm_eq : m.filter (· ≠ 0) = Multiset.replicate (m.filter (· ≠ 0)).card (1 : KrasnerBand) :=
    Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ by
      have hx0 : x ≠ 0 := (Multiset.mem_filter.mp hx).2
      cases x
      · exact (hx0 zero_eq).elim
      · exact one_eq⟩
  have hmap_filt : (m.map φ).filter (· ≠ 0) =
      Multiset.replicate (m.filter (· ≠ 0)).card (1 : B) := by
    calc
      (m.map φ).filter (· ≠ 0)
          = (m.filter ((· ≠ 0) ∘ φ)).map φ := Multiset.filter_map _ _ _
      _ = (m.filter (· ≠ 0)).map φ := by
          congr 1; exact Multiset.filter_congr fun x _ ↦ by simp [hφ0 x]
      _ = (Multiset.replicate (m.filter (· ≠ 0)).card (1 : KrasnerBand)).map φ :=
          congrArg (Multiset.map φ) hm_eq
      _ = Multiset.replicate (m.filter (· ≠ 0)).card (1 : B) := by
          rw [Multiset.map_replicate, map_one]
  rw [← Band.filter_ne_zero_mem_nullSet (m.map φ), ← Band.filter_ne_zero_mem_nullSet m,
    hmap_filt, hm_eq,
    replicate_one_mem_nullSet_iff heps h3 _,
    replicate_one_mem_nullSet_iff eps_krasnerBand triple_one_mem_nullSet _,
    Multiset.card_replicate]

end KrasnerBand

namespace Band

section FieldSpecialization
variable {K : Type u} [Field K]

/-- Over a field `K`, `Band.quotientBandEquivKrasnerQuotient U` intertwines orbit-representative
inversion with field inversion in `KrasnerQuotient U`. -/
theorem quotientBandEquivKrasnerQuotient_mk_inv (U : Subgroup Kˣ) (x : K) :
    quotientBandEquivKrasnerQuotient U (QuotientBand.mk U x⁻¹) =
      HyperringBand.of ((KrasnerQuotient.mk U x)⁻¹) := by
  rw [quotientBandEquivKrasnerQuotient_mk, KrasnerQuotient.inv_mk]

/-- Over any field `K`, every element of `QuotientBand K (⊤ : Subgroup Kˣ)` is `0` or `1`. -/
theorem eq_zero_or_eq_one_of_quotientBand_top (q : QuotientBand K (⊤ : Subgroup Kˣ)) :
    q = 0 ∨ q = 1 := by
  let e := quotientBandEquivKrasnerQuotient (⊤ : Subgroup Kˣ)
  rcases KrasnerQuotient.eq_zero_or_eq_one_of_top (e q).val with h0 | h1
  · exact Or.inl (e.injective ((HyperringBand.ext h0).trans (map_zero e).symm))
  · exact Or.inr (e.injective ((HyperringBand.ext h1).trans (map_one e).symm))

/-- Over any field `K` containing an element `x` distinct from `0` and `1` (`|K| > 2`), the binary
hypersum `1 + 1` in `KrasnerQuotient (⊤ : Subgroup Kˣ)` equals `{0, 1}`. -/
theorem hadd_one_one_krasnerQuotient_top_of_exists_ne_zero_ne_one
    (hK : ∃ x : K, x ≠ 0 ∧ x ≠ 1) :
    HyperAdd.hadd (1 : KrasnerQuotient (⊤ : Subgroup Kˣ)) 1 = {0, 1} := by
  rcases hK with ⟨x, hx0, hx1⟩
  refine Set.Subset.antisymm
    (fun q hq ↦ by simpa using KrasnerQuotient.eq_zero_or_eq_one_of_top q) ?_
  rintro q (rfl | rfl)
  · simp
  · let u : Kˣ := Units.mk0 x hx0
    let v : Kˣ := Units.mk0 (1 - x) (sub_ne_zero.mpr hx1.symm)
    rw [← KrasnerQuotient.mk_one (⊤ : Subgroup Kˣ)]
    refine KrasnerQuotient.mem_hadd_mk_iff.mpr
      ⟨u, Subgroup.mem_top u, v, Subgroup.mem_top v, ?_⟩
    simp [u, v]

/-- Over any field `K` containing an element `x` distinct from `0` and `1`, `{1, 1, 1}` is null in
`HyperringBand (KrasnerQuotient (⊤ : Subgroup Kˣ))`. -/
theorem one_add_one_add_one_mem_krasnerQuotientTop_nullSet
    (hK : ∃ x : K, x ≠ 0 ∧ x ≠ 1) :
    ({(1 : HyperringBand (KrasnerQuotient (⊤ : Subgroup Kˣ))), 1, 1} :
        Multiset (HyperringBand (KrasnerQuotient (⊤ : Subgroup Kˣ)))) ∈
      Band.nullSet := by
  let H := KrasnerQuotient (⊤ : Subgroup Kˣ)
  have h11 : HyperAdd.hadd (1 : H) 1 = {0, 1} :=
    hadd_one_one_krasnerQuotient_top_of_exists_ne_zero_ne_one hK
  rw [HyperringBand.mem_nullSet_iff]
  change (0 : H) ∈ haddList [1, 1, 1]
  rw [haddList_cons_cons, haddList_cons_cons, haddList_singleton, haddLeft_singleton, h11,
    mem_haddLeft_iff]
  exact ⟨1, by simp, by simp [h11]⟩

/-- Over any field `K` containing an element `x` distinct from `0` and `1`, the band
`HyperringBand (KrasnerQuotient (⊤ : Subgroup Kˣ))` is canonically isomorphic to `KrasnerBand`. -/
noncomputable def krasnerQuotientTopBandEquivKrasnerBand
    (hK : ∃ x : K, x ≠ 0 ∧ x ≠ 1) :
    HyperringBand (KrasnerQuotient (⊤ : Subgroup Kˣ)) ≃ᵇ KrasnerBand :=
  let φ₀ : KrasnerBand →*₀ HyperringBand (KrasnerQuotient (⊤ : Subgroup Kˣ)) :=
    { toFun := fun | .zero => 0 | .one => 1
      map_zero' := rfl
      map_one' := rfl
      map_mul' := fun a b ↦ by
        cases a <;> cases b
        · exact (zero_mul _).symm
        · exact (zero_mul _).symm
        · exact (mul_zero _).symm
        · exact (one_mul _).symm }
  have hepsH : Band.eps (HyperringBand (KrasnerQuotient (⊤ : Subgroup Kˣ))) = 1 := by
    rw [HyperringBand.eps_eq]
    exact HyperringBand.ext (KrasnerQuotient.neg_top_eq_self 1)
  have h3H := one_add_one_add_one_mem_krasnerQuotientTop_nullSet hK
  let φ : KrasnerBand →ᵇ HyperringBand (KrasnerQuotient (⊤ : Subgroup Kˣ)) :=
    { toMonoidWithZeroHom := φ₀
      map_nullSet' := fun _ hs ↦ (KrasnerBand.map_mem_nullSet_iff hepsH h3H φ₀).mpr hs }
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · rintro (_ | _) (_ | _) h
      · rfl
      · exact absurd (h : (0 : HyperringBand _) = 1) zero_ne_one
      · exact absurd (h : (1 : HyperringBand _) = 0) one_ne_zero
      · rfl
    · rintro ⟨q⟩
      rcases KrasnerQuotient.eq_zero_or_eq_one_of_top q with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
  (BandEquiv.ofBijectiveReflects φ hbij
    ((BandHom.reflectsNull_def φ).mpr fun _ hs ↦
      (KrasnerBand.map_mem_nullSet_iff hepsH h3H φ₀).mp hs)).symm

/-- Every nonzero element `x ≠ 0` of `K` projects to `1` under
`Band.krasnerQuotientTopBandEquivKrasnerBand`. -/
theorem krasnerQuotientTopBandEquivKrasnerBand_mk_of_ne_zero
    (hK : ∃ x : K, x ≠ 0 ∧ x ≠ 1) {x : K} (hx : x ≠ 0) :
    krasnerQuotientTopBandEquivKrasnerBand hK
        (HyperringBand.of (KrasnerQuotient.mk (⊤ : Subgroup Kˣ) x)) = 1 := by
  rw [KrasnerQuotient.mk_top_eq_one_of_ne_zero hx, HyperringBand.of_one, map_one]

/-- Over any field `K` containing an element `x` distinct from `0` and `1`, the full unit-group
quotient band `QuotientBand K (⊤ : Subgroup Kˣ)` is canonically isomorphic to `KrasnerBand`. -/
noncomputable def quotientBandTopEquivKrasnerBand (hK : ∃ x : K, x ≠ 0 ∧ x ≠ 1) :
    QuotientBand K (⊤ : Subgroup Kˣ) ≃ᵇ KrasnerBand :=
  (quotientBandEquivKrasnerQuotient (⊤ : Subgroup Kˣ)).trans
    (krasnerQuotientTopBandEquivKrasnerBand hK)

/-- Definitional unfolding of `Band.quotientBandTopEquivKrasnerBand`. -/
lemma quotientBandTopEquivKrasnerBand_def (hK : ∃ x : K, x ≠ 0 ∧ x ≠ 1) :
    quotientBandTopEquivKrasnerBand hK =
      (quotientBandEquivKrasnerQuotient (⊤ : Subgroup Kˣ)).trans
        (krasnerQuotientTopBandEquivKrasnerBand hK) := by rfl

/-- Every nonzero element `x ≠ 0` of `K` projects to `1` under
`Band.quotientBandTopEquivKrasnerBand`. -/
theorem quotientBandTopEquivKrasnerBand_mk_of_ne_zero
    (hK : ∃ x : K, x ≠ 0 ∧ x ≠ 1) {x : K} (hx : x ≠ 0) :
    quotientBandTopEquivKrasnerBand hK (QuotientBand.mk (⊤ : Subgroup Kˣ) x) = 1 := by
  rw [quotientBandTopEquivKrasnerBand_def, BandEquiv.trans_apply,
    quotientBandEquivKrasnerQuotient_mk,
    krasnerQuotientTopBandEquivKrasnerBand_mk_of_ne_zero hK hx]

/-- Over any field `K` with `(2 : K) ≠ 0`, `QuotientBand K (⊤ : Subgroup Kˣ)` is isomorphic to
`KrasnerBand`. -/
noncomputable def quotientBandTopEquivKrasnerBandOfTwoNeZero (h2 : (2 : K) ≠ 0) :
    QuotientBand K (⊤ : Subgroup Kˣ) ≃ᵇ KrasnerBand :=
  quotientBandTopEquivKrasnerBand ⟨2, h2, fun h21 ↦ by
    have hsub : (1 : K) + 1 - 1 = 1 - 1 := by rw [one_add_one_eq_two, h21]
    rw [add_sub_cancel_right, sub_self] at hsub
    exact one_ne_zero hsub⟩

/-- Definitional unfolding of `Band.quotientBandTopEquivKrasnerBandOfTwoNeZero`. -/
lemma quotientBandTopEquivKrasnerBandOfTwoNeZero_def (h2 : (2 : K) ≠ 0) :
    quotientBandTopEquivKrasnerBandOfTwoNeZero h2 =
      quotientBandTopEquivKrasnerBand ⟨2, h2, fun h21 ↦ by
        have hsub : (1 : K) + 1 - 1 = 1 - 1 := by rw [one_add_one_eq_two, h21]
        rw [add_sub_cancel_right, sub_self] at hsub
        exact one_ne_zero hsub⟩ := by rfl

/-- Over any characteristic-zero field `K`, `QuotientBand K (⊤ : Subgroup Kˣ)` is isomorphic to
`KrasnerBand`. -/
noncomputable def quotientBandTopEquivKrasnerBandOfCharZero [CharZero K] :
    QuotientBand K (⊤ : Subgroup Kˣ) ≃ᵇ KrasnerBand :=
  quotientBandTopEquivKrasnerBandOfTwoNeZero two_ne_zero

/-- Definitional unfolding of `Band.quotientBandTopEquivKrasnerBandOfCharZero`. -/
lemma quotientBandTopEquivKrasnerBandOfCharZero_def [CharZero K] :
    quotientBandTopEquivKrasnerBandOfCharZero (K := K) =
      quotientBandTopEquivKrasnerBandOfTwoNeZero two_ne_zero := by rfl

/-- Exact field-order characterization: for any field `K`, the quotient idyll
`QuotientBand K (⊤ : Subgroup Kˣ)` is isomorphic as a band to `KrasnerBand` if and only if `K`
has an element distinct from `0` and `1` (ruling out two-element fields, where `{1, 1, 1}` is
non-null). -/
theorem nonempty_quotientBandTop_bandEquiv_krasnerBand_iff :
    Nonempty (QuotientBand K (⊤ : Subgroup Kˣ) ≃ᵇ KrasnerBand) ↔
      ∃ x : K, x ≠ 0 ∧ x ≠ 1 := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun hK ↦ ⟨quotientBandTopEquivKrasnerBand hK⟩⟩
  by_contra hK
  push Not at hK
  have h11 : (1 : K) + 1 = 0 := by
    rcases eq_or_ne ((1 : K) + 1) 0 with h0 | hne0
    · exact h0
    · have h1 := hK ((1 : K) + 1) hne0
      have hsub : (1 : K) + 1 - 1 = 1 - 1 := by rw [h1]
      rw [add_sub_cancel_right, sub_self] at hsub
      exact absurd hsub one_ne_zero
  have hunit : ∀ u : Kˣ, (u : K) = 1 := fun u ↦ hK (u : K) u.ne_zero
  have hk3 : ({(1 : KrasnerBand), 1, 1} : Multiset KrasnerBand) ∈ Band.nullSet := by
    change (Multiset.filter (· = 1) ({(1 : KrasnerBand), 1, 1} : Multiset KrasnerBand)).card ≠ 1
    decide
  have h3 := e.symm.toBandHom.map_nullSet hk3
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    BandEquiv.coe_toBandHom, map_one] at h3
  have hm : (PointedFormalSum.of (1 : QuotientBand K (⊤ : Subgroup Kˣ)) +
      PointedFormalSum.of 1 + PointedFormalSum.of 1) ∈
      Band.nullIdeal (QuotientBand K (⊤ : Subgroup Kˣ)) := by
    have hm' := (Band.multiset_sum_map_of_mem_nullIdeal_iff
      ({(1 : QuotientBand K (⊤ : Subgroup Kˣ)), 1, 1} : Multiset _)).mpr h3
    simpa [Multiset.insert_eq_cons, add_assoc] using hm'
  have hsum : (∑ _ : Fin 3, PointedFormalSum.of (QuotientBand.mk (⊤ : Subgroup Kˣ) (1 : K))) ∈
      Band.nullIdeal (QuotientBand K (⊤ : Subgroup Kˣ)) := by
    rw [Fin.sum_univ_three]
    simpa [QuotientBand.mk_one, add_assoc] using hm
  rcases (sum_of_quotientBand_mk_mem_nullIdeal_iff (⊤ : Subgroup Kˣ)
      (fun _ : Fin 3 ↦ (1 : K))).mp hsum with ⟨u, _, hu⟩
  rw [Fin.sum_univ_three, hunit (u 0), hunit (u 1), hunit (u 2), mul_one, h11, zero_add] at hu
  exact one_ne_zero hu

end FieldSpecialization

end Band

end
