module

public import PaperLib.GroupTheory.SpecificGroups.NValuedGroup.Basic
public import Mathlib.Algebra.Group.Action.End
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.TypeTags.Finite
public import Mathlib.Data.Fintype.Basic
public import Mathlib.GroupTheory.GroupAction.Defs

import Mathlib.Data.List.OfFn

/-!
# Buchstaber's Coset Group Construction

This file formalizes Buchstaber's coset group construction: given an ordinary group `G` and a
finite group `H` acting on `G` by group automorphisms (`MulDistribMulAction H G`), the orbit
quotient `CosetSpace H G = MulAction.orbitRel.Quotient H G` carries a canonical `n`-valued group
structure (`n = Fintype.card H`) with multiplication
`ν(π(u), π(v)) = [ π(u * (h • v)) | h ∈ H ]`, unit `π(1)`, and inversion `π(u) ↦ π(u⁻¹)`.

We also provide the explicit specialization to actions induced by a group homomorphism
`φ : H →* MulAut G` (`CosetAutQuot φ`), cyclic actions `Multiplicative (Fin n) →* MulAut G`,
arity-cast transfer `ofArityEq`, power characterization `mem_cosetNValuedGroup_nvPow`, cyclicity
criteria, equivariant functoriality, and nontrivial finite and infinite coset group witnesses.

## Main definitions

* `PaperLib.Group.NValuedGroup.CosetSpace`, `PaperLib.Group.NValuedGroup.cosetProj`: orbit space
  and quotient projection for a group action `MulAction H G`.
* `PaperLib.Group.NValuedGroup.cosetNValuedGroup`: Buchstaber's `n`-valued group instance on
  `CosetSpace H G` for `n = Fintype.card H`.
* `PaperLib.Group.NValuedGroup.ofArityEq`: arity transfer of `NValuedGroup` across `m = n`.
* `PaperLib.Group.NValuedGroup.mulDistribMulActionCompHom`,
  `PaperLib.Group.NValuedGroup.CosetAutQuot`,
  `PaperLib.Group.NValuedGroup.instNValuedGroupCosetAutQuot`: coset groups from a homomorphism
  `φ : H →* MulAut G`.
* `PaperLib.Group.NValuedGroup.cosetHomOfEquivariant`,
  `PaperLib.Group.NValuedGroup.cosetEquivOfEquivariant`: functoriality with respect to
  equivariant group homomorphisms and isomorphisms.
* `PaperLib.Group.NValuedGroup.cosetIntEquivNatTwoValued`: canonical isomorphism between the
  2-valued coset group of `Multiplicative ℤ` modulo inversion and
  `PaperLib.Group.NValuedGroup.natTwoValued`.

## Main results

* `PaperLib.Group.NValuedGroup.mem_cosetNValuedGroup_nvPow`,
  `PaperLib.Group.NValuedGroup.mem_cosetNValuedGroup_nvPow_succ`: word-level characterization of
  `n`-valued powers in a coset group, including normalization of the leading automorphism factor
  to `1`.
* `PaperLib.Group.NValuedGroup.cosetNValuedGroup_isCyclic_of_forall_exists`,
  `PaperLib.Group.NValuedGroup.cosetNValuedGroup_isCyclic_of_mem_submonoid`: cyclicity criteria
  for coset groups.
* `PaperLib.Group.NValuedGroup.cosetPermFin3_nontrivial_mul`: non-degenerate 2-valued coset
  group on the non-abelian finite group `Equiv.Perm (Fin 3)`.

## References

* V. M. Buchstaber and E. G. Rees, *Multivalued groups, their representations and Hopf algebras*,
  Transform. Groups **2** (1997), 325–349, DOI `10.1007/bf01234539`.
* V. M. Buchstaber, *n-valued groups: theory and applications*, Moscow Math. J. **6** (2006),
  57–84, DOI `10.17323/1609-4514-2006-6-1-57-84`.
* Mikhail Kornev, *$n$-valued Coset Groups and Dynamics*, arXiv:2401.12718 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open scoped PaperLib.Sym

namespace PaperLib.Group.NValuedGroup

section OrbitSpace

variable (H G : Type*) [Group H] [MulAction H G]

/-- The orbit quotient space `G / H` underlying Buchstaber's coset group construction. -/
abbrev CosetSpace : Type _ :=
  MulAction.orbitRel.Quotient H G

/-- The canonical quotient projection `G → CosetSpace H G`. -/
def cosetProj (g : G) : CosetSpace H G :=
  Quotient.mk (MulAction.orbitRel H G) g

variable {H G}

/-- The quotient projection `cosetProj H G` is surjective. -/
theorem cosetProj_surjective : Function.Surjective (cosetProj H G) :=
  fun x ↦ Quotient.inductionOn x fun g ↦ ⟨g, rfl⟩

/-- Elements in the same `H`-orbit have the same image under `cosetProj`. -/
@[simp]
theorem cosetProj_smul (h : H) (g : G) : cosetProj H G (h • g) = cosetProj H G g :=
  Quotient.sound ⟨h, rfl⟩

/-- Two elements of `G` project to the same point of `CosetSpace H G` iff one lies in the
`H`-orbit of the other. -/
theorem cosetProj_eq_iff {x y : G} :
    cosetProj H G x = cosetProj H G y ↔ ∃ h : H, h • y = x :=
  Quotient.eq (r := MulAction.orbitRel H G)

/-- Orbit-membership characterization of equality under `cosetProj`. -/
theorem cosetProj_eq_iff_mem_orbit {x y : G} :
    cosetProj H G x = cosetProj H G y ↔ x ∈ MulAction.orbit H y :=
  cosetProj_eq_iff

/-- Induction principle on `CosetSpace H G` via `cosetProj`. -/
theorem cosetProj_induction {motive : CosetSpace H G → Prop}
    (h : ∀ g : G, motive (cosetProj H G g)) (x : CosetSpace H G) : motive x :=
  Quotient.ind h x

/-- Binary induction principle on `CosetSpace H G` via `cosetProj`. -/
theorem cosetProj_induction₂ {motive : CosetSpace H G → CosetSpace H G → Prop}
    (h : ∀ u v : G, motive (cosetProj H G u) (cosetProj H G v))
    (x y : CosetSpace H G) : motive x y :=
  Quotient.ind₂ h x y

end OrbitSpace

/-- Under an automorphism action, only `1 : G` projects to `cosetProj H G 1`. -/
@[simp]
theorem cosetProj_eq_one_iff {H G : Type*} [Group H] [Group G] [MulDistribMulAction H G]
    {g : G} :
    cosetProj H G g = cosetProj H G 1 ↔ g = 1 := by
  rw [cosetProj_eq_iff]
  simp [smul_one, eq_comm]

section CosetGroupConstruction

variable (H G : Type*) [Group H] [Group G] [MulDistribMulAction H G]

/-- Inversion on `CosetSpace H G`, induced by group inversion `u ↦ u⁻¹` on `G`. -/
def cosetInv : CosetSpace H G → CosetSpace H G :=
  Quotient.lift (fun u : G ↦ cosetProj H G u⁻¹) fun u₁ u₂ hu ↦ by
    obtain ⟨a, ha⟩ := hu
    dsimp only at ha
    rw [← ha, ← smul_inv', cosetProj_smul]

/-- Evaluation of `cosetInv` on quotient representatives. -/
@[simp]
theorem cosetInv_cosetProj (g : G) : cosetInv H G (cosetProj H G g) = cosetProj H G g⁻¹ := by
  rfl

variable [Fintype H]

/-- Buchstaber's `n`-valued coset multiplication on `CosetSpace H G`, sending `(π(u), π(v))` to
the symmetric power `[π(u * (h • v)) | h ∈ H]` of cardinality `Fintype.card H`. -/
noncomputable def cosetMul :
    CosetSpace H G → CosetSpace H G → Sym (CosetSpace H G) (Fintype.card H) :=
  Quotient.lift₂
    (fun u v ↦
      Sym.mk ((Finset.univ : Finset H).val.map fun h ↦ cosetProj H G (u * (h • v)))
        (by rw [Multiset.card_map, Finset.card_val, Finset.card_univ]))
    (fun u₁ v₁ u₂ v₂ hu hv ↦ by
      obtain ⟨a, ha⟩ := hu
      obtain ⟨b, hb⟩ := hv
      dsimp only at ha hb
      subst ha hb
      apply Sym.ext
      have hfun : (fun h : H ↦ cosetProj H G ((a • u₂) * (h • (b • v₂)))) =
          (fun h : H ↦ cosetProj H G (u₂ * ((a⁻¹ * h * b) • v₂))) := by
        funext h
        have hact : h • (b • v₂) = a • ((a⁻¹ * h * b) • v₂) := by
          rw [mul_smul, mul_smul, smul_inv_smul]
        rw [hact, ← smul_mul', cosetProj_smul]
      let e : H ≃ H :=
        { toFun := fun h ↦ a⁻¹ * h * b
          invFun := fun h ↦ a * h * b⁻¹
          left_inv := fun h ↦ by simp [mul_assoc]
          right_inv := fun h ↦ by simp [mul_assoc] }
      change ((Finset.univ : Finset H).val.map
          fun h ↦ cosetProj H G ((a • u₂) * (h • (b • v₂)))) =
        (Finset.univ : Finset H).val.map fun h ↦ cosetProj H G (u₂ * (h • v₂))
      rw [hfun]
      have hmap : ((Finset.univ : Finset H).val.map
            fun h : H ↦ cosetProj H G (u₂ * ((a⁻¹ * h * b) • v₂))) =
          ((Finset.univ : Finset H).val.map (⇑e)).map
            (fun k : H ↦ cosetProj H G (u₂ * (k • v₂))) := by
        rw [Multiset.map_map]
        rfl
      rw [hmap, Multiset.map_univ_val_equiv e])

/-- Evaluation of `cosetMul` on quotient representatives. -/
theorem cosetMul_cosetProj (u v : G) :
    cosetMul H G (cosetProj H G u) (cosetProj H G v) =
      Sym.mk ((Finset.univ : Finset H).val.map fun h ↦ cosetProj H G (u * (h • v)))
        (by rw [Multiset.card_map, Finset.card_val, Finset.card_univ]) := by
  rfl

variable {H G}

/-- Membership in `cosetMul H G (cosetProj H G u) (cosetProj H G v)`. -/
theorem mem_cosetMul_cosetProj {u v : G} {z : CosetSpace H G} :
    z ∈ cosetMul H G (cosetProj H G u) (cosetProj H G v) ↔
      ∃ h : H, cosetProj H G (u * (h • v)) = z := by
  rw [cosetMul_cosetProj, Sym.mem_mk, Multiset.mem_map]
  simp

/-- Any product `cosetProj H G (u * (h • v))` lies in `cosetMul` of the projections. -/
theorem cosetProj_mul_smul_mem_cosetMul (u v : G) (h : H) :
    cosetProj H G (u * (h • v)) ∈ cosetMul H G (cosetProj H G u) (cosetProj H G v) :=
  mem_cosetMul_cosetProj.2 ⟨h, rfl⟩

/-- Associativity of `cosetMul` on `CosetSpace H G`. -/
theorem cosetMul_assoc (x y z : CosetSpace H G) :
    PaperLib.Sym.bind (cosetMul H G y z) (cosetMul H G x) =
      PaperLib.Sym.bind (cosetMul H G x y) (fun t ↦ cosetMul H G t z) := by
  induction x using cosetProj_induction with | h u =>
  induction y using cosetProj_induction with | h v =>
  induction z using cosetProj_induction with | h w =>
  apply Sym.ext
  rw [PaperLib.Sym.coe_bind, PaperLib.Sym.coe_bind, cosetMul_cosetProj, cosetMul_cosetProj,
    Sym.coe_mk, Sym.coe_mk, Multiset.bind_map, Multiset.bind_map]
  have hlhs : ((Finset.univ : Finset H).val.bind fun h₂ : H ↦
      ((cosetMul H G (cosetProj H G u) (cosetProj H G (v * (h₂ • w))) :
        Sym (CosetSpace H G) (Fintype.card H)) : Multiset (CosetSpace H G))) =
      (Finset.univ : Finset H).val.bind fun h₂ : H ↦
        (Finset.univ : Finset H).val.map fun h₁ : H ↦
          cosetProj H G (u * (h₁ • v) * ((h₁ * h₂) • w)) := by
    refine Multiset.bind_congr fun h₂ _ ↦ ?_
    rw [cosetMul_cosetProj, Sym.coe_mk]
    refine Multiset.map_congr rfl fun h₁ _ ↦ ?_
    rw [smul_mul', mul_smul, mul_assoc]
  have hrhs : ((Finset.univ : Finset H).val.bind fun h₁ : H ↦
      ((cosetMul H G (cosetProj H G (u * (h₁ • v))) (cosetProj H G w) :
        Sym (CosetSpace H G) (Fintype.card H)) : Multiset (CosetSpace H G))) =
      (Finset.univ : Finset H).val.bind fun h₁ : H ↦
        (Finset.univ : Finset H).val.map fun k : H ↦
          cosetProj H G (u * (h₁ • v) * (k • w)) := by
    refine Multiset.bind_congr fun h₁ _ ↦ ?_
    rw [cosetMul_cosetProj, Sym.coe_mk]
  have hcomm : ∀ (s t : Multiset H) (f : H → H → CosetSpace H G),
      (s.bind fun b ↦ t.map (f b)) = t.bind fun a ↦ s.map (fun b ↦ f b a) := by
    intro s t f
    induction s using Multiset.induction with
    | empty => simp
    | cons b s ih =>
      simp only [Multiset.cons_bind, Multiset.map_cons, ih]
      clear ih
      induction t using Multiset.induction with
      | empty => simp
      | cons a t iht =>
        simp only [Multiset.map_cons, Multiset.cons_bind, Multiset.cons_add]
        rw [← iht, add_left_comm]
  rw [hlhs, hrhs, hcomm]
  refine Multiset.bind_congr fun h₁ _ ↦ ?_
  have hmap : ((Finset.univ : Finset H).val.map
        fun h₂ : H ↦ cosetProj H G (u * (h₁ • v) * ((h₁ * h₂) • w))) =
      ((Finset.univ : Finset H).val.map (⇑(Equiv.mulLeft h₁))).map
        (fun k : H ↦ cosetProj H G (u * (h₁ • v) * (k • w))) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, Multiset.map_univ_val_equiv (Equiv.mulLeft h₁)]

/-- Left unit law for `cosetMul`. -/
theorem one_cosetMul (x : CosetSpace H G) :
    cosetMul H G (cosetProj H G 1) x = Sym.replicate (Fintype.card H) x := by
  induction x using cosetProj_induction with | h v =>
  apply Sym.ext
  rw [cosetMul_cosetProj, Sym.coe_mk, Sym.coe_replicate]
  have hconst : (fun h : H ↦ cosetProj H G (1 * (h • v))) =
      fun _ : H ↦ cosetProj H G v := by
    funext h
    rw [one_mul, cosetProj_smul]
  rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- Right unit law for `cosetMul`. -/
theorem cosetMul_one (x : CosetSpace H G) :
    cosetMul H G x (cosetProj H G 1) = Sym.replicate (Fintype.card H) x := by
  induction x using cosetProj_induction with | h u =>
  apply Sym.ext
  rw [cosetMul_cosetProj, Sym.coe_mk, Sym.coe_replicate]
  have hconst : (fun h : H ↦ cosetProj H G (u * (h • (1 : G)))) =
      fun _ : H ↦ cosetProj H G u := by
    funext h
    rw [smul_one, mul_one]
  rw [hconst, Multiset.map_const', Finset.card_val, Finset.card_univ]

/-- Left inverse law for `cosetMul` and `cosetInv`. -/
theorem cosetInv_cosetMul (x : CosetSpace H G) :
    cosetProj H G 1 ∈ cosetMul H G (cosetInv H G x) x := by
  induction x using cosetProj_induction with | h u =>
  rw [cosetInv_cosetProj, mem_cosetMul_cosetProj]
  exact ⟨1, by simp⟩

/-- Right inverse law for `cosetMul` and `cosetInv`. -/
theorem cosetMul_cosetInv (x : CosetSpace H G) :
    cosetProj H G 1 ∈ cosetMul H G x (cosetInv H G x) := by
  induction x using cosetProj_induction with | h u =>
  rw [cosetInv_cosetProj, mem_cosetMul_cosetProj]
  exact ⟨1, by simp⟩

variable (H G)

/-- Buchstaber's coset group theorem: if a finite group `H` acts on a group `G` by group
automorphisms, then the orbit space `CosetSpace H G` carries an `(Fintype.card H)`-valued group
structure. -/
@[expose, instance_reducible]
noncomputable def cosetNValuedGroup : NValuedGroup (CosetSpace H G) (Fintype.card H) where
  nvMul := cosetMul H G
  one := cosetProj H G 1
  nvInv := cosetInv H G
  nvMul_assoc := cosetMul_assoc
  one_nvMul := one_cosetMul
  nvMul_one := cosetMul_one
  nvInv_nvMul := cosetInv_cosetMul
  nvMul_nvInv := cosetMul_cosetInv

variable {H G}

/-- The unit element of `cosetNValuedGroup H G` is `cosetProj H G 1`. -/
@[simp]
theorem cosetNValuedGroup_one :
    (cosetNValuedGroup H G).one = cosetProj H G 1 := by
  rfl

/-- Inversion in `cosetNValuedGroup H G` sends `cosetProj H G g` to `cosetProj H G g⁻¹`. -/
@[simp]
theorem cosetNValuedGroup_nvInv (g : G) :
    (cosetNValuedGroup H G).nvInv (cosetProj H G g) = cosetProj H G g⁻¹ := by
  rfl

/-- Multiplication in `cosetNValuedGroup H G` agrees with `cosetMul H G`. -/
@[simp]
theorem cosetNValuedGroup_nvMul (x y : CosetSpace H G) :
    (cosetNValuedGroup H G).nvMul x y = cosetMul H G x y := by
  rfl

/-- Membership in `nvMul` for `cosetNValuedGroup H G` on representatives. -/
theorem mem_cosetNValuedGroup_nvMul {u v : G} {z : CosetSpace H G} :
    z ∈ (cosetNValuedGroup H G).nvMul (cosetProj H G u) (cosetProj H G v) ↔
      ∃ h : H, cosetProj H G (u * (h • v)) = z :=
  mem_cosetMul_cosetProj

end CosetGroupConstruction

/-- When `G` is abelian, the coset group `cosetNValuedGroup H G` has commutative multiplication. -/
theorem cosetNValuedGroup_comm_of_comm {H G : Type*} [Group H] [Fintype H] [CommGroup G]
    [MulDistribMulAction H G] (x y : CosetSpace H G) :
    (cosetNValuedGroup H G).nvMul x y = (cosetNValuedGroup H G).nvMul y x := by
  induction x using cosetProj_induction with | h u =>
  induction y using cosetProj_induction with | h v =>
  apply Sym.ext
  simp only [cosetNValuedGroup_nvMul, cosetMul_cosetProj, Sym.coe_mk]
  have hfun : (fun h : H ↦ cosetProj H G (u * (h • v))) =
      (fun h : H ↦ cosetProj H G (v * (h⁻¹ • u))) := by
    funext h
    have hact : u * (h • v) = h • (v * (h⁻¹ • u)) := by
      rw [smul_mul', smul_inv_smul, mul_comm]
    rw [hact, cosetProj_smul]
  rw [hfun]
  have hmap : ((Finset.univ : Finset H).val.map fun h : H ↦ cosetProj H G (v * (h⁻¹ • u))) =
      ((Finset.univ : Finset H).val.map (⇑(Equiv.inv H))).map
        (fun k : H ↦ cosetProj H G (v * (k • u))) := by
    rw [Multiset.map_map]
    rfl
  rw [hmap, Multiset.map_univ_val_equiv (Equiv.inv H)]

section PowersAndCyclicity

variable {H G : Type*} [Group H] [Fintype H] [Group G] [MulDistribMulAction H G]

/-- Characterization of the `k`-th `n`-valued power of `cosetProj H G g` in `cosetNValuedGroup H G`
as the projections of `k`-fold products `(hs 0 • g) * ... * (hs (k - 1) • g)`. -/
theorem mem_cosetNValuedGroup_nvPow (g : G) (k : ℕ) (z : CosetSpace H G) :
    z ∈ @nvPow (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G) (cosetProj H G g) k ↔
      ∃ hs : Fin k → H, z = cosetProj H G (List.ofFn fun i ↦ hs i • g).prod := by
  induction k generalizing z with
  | zero =>
    rw [@mem_nvPow_zero (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G)]
    simp [List.ofFn_zero]
  | succ k ih =>
    rw [@mem_nvPow_succ (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G)]
    constructor
    · rintro ⟨w, hw, hz⟩
      obtain ⟨hs, rfl⟩ := (ih w).1 hw
      rw [mem_cosetNValuedGroup_nvMul] at hz
      obtain ⟨h, rfl⟩ := hz
      refine ⟨Fin.snoc hs h, ?_⟩
      rw [List.ofFn_succ', List.prod_concat]
      simp [Fin.snoc_castSucc, Fin.snoc_last]
    · rintro ⟨hs, rfl⟩
      refine ⟨cosetProj H G (List.ofFn fun i : Fin k ↦ hs i.castSucc • g).prod, ?_, ?_⟩
      · exact (ih _).2 ⟨fun i ↦ hs i.castSucc, rfl⟩
      · rw [mem_cosetNValuedGroup_nvMul]
        refine ⟨hs (Fin.last k), ?_⟩
        rw [List.ofFn_succ', List.prod_concat]

/-- Positive-power refinement of `mem_cosetNValuedGroup_nvPow`: the first automorphism factor in
`nvPow (cosetProj H G g) (k + 1)` may always be normalized to `1 : H`. -/
theorem mem_cosetNValuedGroup_nvPow_succ (g : G) (k : ℕ) (z : CosetSpace H G) :
    z ∈ @nvPow (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G)
        (cosetProj H G g) (k + 1) ↔
      ∃ hs : Fin (k + 1) → H,
        hs 0 = 1 ∧ z = cosetProj H G (List.ofFn fun i ↦ hs i • g).prod := by
  rw [mem_cosetNValuedGroup_nvPow]
  constructor
  · rintro ⟨hs, rfl⟩
    let a : H := hs 0
    refine ⟨fun i ↦ a⁻¹ * hs i, inv_mul_cancel a, ?_⟩
    have hmap : a⁻¹ • (List.ofFn fun i : Fin (k + 1) ↦ hs i • g).prod =
        (List.ofFn fun i : Fin (k + 1) ↦ (a⁻¹ * hs i) • g).prod := by
      have hhom := (MulDistribMulAction.toMonoidHom G a⁻¹).map_list_prod
        (List.ofFn fun i : Fin (k + 1) ↦ hs i • g)
      change a⁻¹ • (List.ofFn fun i : Fin (k + 1) ↦ hs i • g).prod =
        ((List.ofFn fun i : Fin (k + 1) ↦ hs i • g).map fun x ↦ a⁻¹ • x).prod at hhom
      rw [hhom, List.map_ofFn]
      congr 1
      apply congrArg List.ofFn
      funext i
      exact (mul_smul a⁻¹ (hs i) g).symm
    rw [← hmap, cosetProj_smul]
  · rintro ⟨hs, -, hz⟩
    exact ⟨hs, hz⟩

/-- Square characterization in `cosetNValuedGroup H G`:
`z ∈ nvPow (cosetProj H G g) 2 ↔ ∃ h : H, z = cosetProj H G (g * (h • g))`. -/
theorem mem_cosetNValuedGroup_nvPow_two (g : G) (z : CosetSpace H G) :
    z ∈ @nvPow (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G) (cosetProj H G g) 2 ↔
      ∃ h : H, z = cosetProj H G (g * (h • g)) := by
  rw [mem_cosetNValuedGroup_nvPow_succ]
  constructor
  · rintro ⟨hs, hs0, rfl⟩
    refine ⟨hs 1, ?_⟩
    simp [List.ofFn_succ, hs0]
  · rintro ⟨h, rfl⟩
    refine ⟨Fin.cons 1 (fun _ ↦ h), rfl, ?_⟩
    simp [List.ofFn_succ]

/-- Every element `(List.ofFn fun i : Fin k ↦ hs i • g).prod` projects into
`nvPow (cosetProj H G g) k`. -/
theorem cosetProj_prod_mem_nvPow (g : G) {k : ℕ} (hs : Fin k → H) :
    cosetProj H G (List.ofFn fun i ↦ hs i • g).prod ∈
      @nvPow (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G) (cosetProj H G g) k :=
  (mem_cosetNValuedGroup_nvPow g k _).2 ⟨hs, rfl⟩

/-- If every element of `G` has the same `H`-orbit as a positive word `(List.ofFn (hs · • g)).prod`,
then `cosetNValuedGroup H G` is cyclic with generator `cosetProj H G g`. -/
theorem cosetNValuedGroup_isCyclic_of_forall_exists (g : G)
    (hgen : ∀ y : G, ∃ k : ℕ, 0 < k ∧
      ∃ hs : Fin k → H, cosetProj H G y = cosetProj H G (List.ofFn fun i ↦ hs i • g).prod) :
    @IsCyclic (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G) := by
  rw [@isCyclic_iff (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G)]
  refine ⟨cosetProj H G g, fun x ↦ ?_⟩
  induction x using cosetProj_induction with | h y =>
  obtain ⟨k, hkpos, hs, hy⟩ := hgen y
  exact ⟨k, hkpos, hy ▸ cosetProj_prod_mem_nvPow g hs⟩

/-- Submonoid-generation cyclicity criterion: if every element of `G` belongs to the submonoid
generated by the `H`-orbit of `g`, and `1` appears as a nonempty product of elements from that
orbit (for example when `g` has finite order or `g⁻¹ ∈ MulAction.orbit H g`), then
`cosetNValuedGroup H G` is cyclic. -/
theorem cosetNValuedGroup_isCyclic_of_mem_submonoid (g : G)
    (hsub : Submonoid.closure (MulAction.orbit H g) = ⊤)
    (hone : ∃ k : ℕ, 0 < k ∧
      ∃ hs : Fin k → H, (List.ofFn fun i ↦ hs i • g).prod = 1) :
    @IsCyclic (CosetSpace H G) (Fintype.card H) (cosetNValuedGroup H G) := by
  have hprod : ∀ y : G, y ∈ Submonoid.closure (MulAction.orbit H g) →
      ∃ k : ℕ, ∃ hs : Fin k → H, (List.ofFn fun i ↦ hs i • g).prod = y := by
    intro y hy
    induction hy using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact ⟨1, fun _ ↦ h, by simp [List.ofFn_succ]⟩
    | one =>
      exact ⟨0, Fin.elim0, by simp [List.ofFn_zero]⟩
    | mul x₁ x₂ _ _ ih₁ ih₂ =>
      obtain ⟨k₁, hs₁, rfl⟩ := ih₁
      obtain ⟨k₂, hs₂, rfl⟩ := ih₂
      refine ⟨k₁ + k₂, Fin.append hs₁ hs₂, ?_⟩
      have hfun : (fun i : Fin (k₁ + k₂) ↦ Fin.append hs₁ hs₂ i • g) =
          Fin.append (fun i : Fin k₁ ↦ hs₁ i • g) (fun i : Fin k₂ ↦ hs₂ i • g) := by
        funext i
        refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i <;> simp
      rw [hfun, List.ofFn_fin_append, List.prod_append]
  refine cosetNValuedGroup_isCyclic_of_forall_exists g fun y ↦ ?_
  by_cases hy1 : y = 1
  · subst hy1
    obtain ⟨k, hkpos, hs, h1⟩ := hone
    exact ⟨k, hkpos, hs, congrArg (cosetProj H G) h1.symm⟩
  · have hy_mem : y ∈ Submonoid.closure (MulAction.orbit H g) := by
      rw [hsub]
      trivial
    obtain ⟨k, hs, hpy⟩ := hprod y hy_mem
    cases k with
    | zero =>
      simp [List.ofFn_zero] at hpy
      exact absurd hpy.symm hy1
    | succ k' =>
      exact ⟨k' + 1, Nat.succ_pos k', hs, congrArg (cosetProj H G) hpy.symm⟩

end PowersAndCyclicity

section ArityTransfer

/-- Transfer an `m`-valued group structure to an `n`-valued group structure along `h : m = n`
using `Sym.cast h`. -/
@[expose, instance_reducible]
def ofArityEq {X : Type*} {m n : ℕ} (h : m = n) (inst : NValuedGroup X m) :
    NValuedGroup X n where
  nvMul x y := Sym.cast h (inst.nvMul x y)
  one := inst.one
  nvInv := inst.nvInv
  nvMul_assoc x y z := by
    subst h
    simpa using inst.nvMul_assoc x y z
  one_nvMul x := by simp [inst.one_nvMul]
  nvMul_one x := by simp [inst.nvMul_one]
  nvInv_nvMul x := by simp [inst.nvInv_nvMul]
  nvMul_nvInv x := by simp [inst.nvMul_nvInv]

/-- The unit element of `ofArityEq h inst` equals `inst.one`. -/
@[simp]
theorem ofArityEq_one {X : Type*} {m n : ℕ} (h : m = n) (inst : NValuedGroup X m) :
    (ofArityEq h inst).one = inst.one := by
  rfl

/-- Inversion in `ofArityEq h inst` equals `inst.nvInv`. -/
@[simp]
theorem ofArityEq_nvInv {X : Type*} {m n : ℕ} (h : m = n) (inst : NValuedGroup X m) (x : X) :
    (ofArityEq h inst).nvInv x = inst.nvInv x := by
  rfl

/-- Multiplication in `ofArityEq h inst` casts `inst.nvMul` via `Sym.cast h`. -/
@[simp]
theorem ofArityEq_nvMul {X : Type*} {m n : ℕ} (h : m = n) (inst : NValuedGroup X m) (x y : X) :
    (ofArityEq h inst).nvMul x y = Sym.cast h (inst.nvMul x y) := by
  rfl

/-- Membership in `nvMul` is invariant under `ofArityEq`. -/
theorem mem_ofArityEq_nvMul {X : Type*} {m n : ℕ} (h : m = n) (inst : NValuedGroup X m)
    {x y z : X} :
    z ∈ (ofArityEq h inst).nvMul x y ↔ z ∈ inst.nvMul x y := by
  rfl

/-- Coerced to multisets, `nvPow` is invariant under `ofArityEq`. -/
theorem coe_nvPow_ofArityEq {X : Type*} {m n : ℕ} (h : m = n) (inst : NValuedGroup X m)
    (x : X) (k : ℕ) :
    ((@nvPow X n (ofArityEq h inst) x k : Sym X (n ^ k)) : Multiset X) =
      ((@nvPow X m inst x k : Sym X (m ^ k)) : Multiset X) := by
  subst h
  rfl

/-- Membership in `nvPow` is invariant under `ofArityEq`. -/
@[simp]
theorem mem_nvPow_ofArityEq {X : Type*} {m n : ℕ} (h : m = n) (inst : NValuedGroup X m)
    {x y : X} {k : ℕ} :
    y ∈ @nvPow X n (ofArityEq h inst) x k ↔ y ∈ @nvPow X m inst x k := by
  subst h
  rfl

/-- Cyclicity is invariant under `ofArityEq`. -/
theorem isCyclic_ofArityEq_iff {X : Type*} {m n : ℕ} (h : m = n) (inst : NValuedGroup X m) :
    @IsCyclic X n (ofArityEq h inst) ↔ @IsCyclic X m inst := by
  subst h
  rfl

end ArityTransfer

section AutHomCoset

/-- A group homomorphism `φ : H →* MulAut G` induces a `MulDistribMulAction H G`. -/
@[expose, instance_reducible]
def mulDistribMulActionCompHom {H G : Type*} [Group H] [Group G]
    (φ : H →* MulAut G) : MulDistribMulAction H G where
  smul h g := φ h g
  one_smul g := by change φ 1 g = g; simp
  mul_smul h₁ h₂ g := by change φ (h₁ * h₂) g = φ h₁ (φ h₂ g); simp [MulAut.mul_apply]
  smul_one h := (φ h).map_one
  smul_mul h g₁ g₂ := (φ h).map_mul g₁ g₂

/-- Scalar multiplication in `mulDistribMulActionCompHom φ` acts via `φ`. -/
@[simp]
theorem mulDistribMulActionCompHom_smul {H G : Type*} [Group H] [Group G]
    (φ : H →* MulAut G) (h : H) (g : G) :
    (mulDistribMulActionCompHom φ).smul h g = φ h g := by
  rfl

/-- Orbit space `G / φ(H)` associated with an automorphism homomorphism `φ : H →* MulAut G`. -/
@[expose]
def CosetAutQuot {H G : Type*} [Group H] [Group G] (φ : H →* MulAut G) : Type _ :=
  @CosetSpace H G _ (mulDistribMulActionCompHom φ).toMulAction

/-- Quotient projection `G → CosetAutQuot φ`. -/
def cosetAutProj {H G : Type*} [Group H] [Group G] (φ : H →* MulAut G) (g : G) :
    CosetAutQuot φ :=
  @cosetProj H G _ (mulDistribMulActionCompHom φ).toMulAction g

/-- The quotient projection `cosetAutProj φ` is surjective. -/
theorem cosetAutProj_surjective {H G : Type*} [Group H] [Group G] (φ : H →* MulAut G) :
    Function.Surjective (cosetAutProj φ) :=
  @cosetProj_surjective H G _ (mulDistribMulActionCompHom φ).toMulAction

/-- Elements in the same `φ(H)`-orbit have equal projections in `CosetAutQuot φ`. -/
@[simp]
theorem cosetAutProj_apply {H G : Type*} [Group H] [Group G] (φ : H →* MulAut G)
    (h : H) (g : G) :
    cosetAutProj φ (φ h g) = cosetAutProj φ g :=
  @cosetProj_smul H G _ (mulDistribMulActionCompHom φ).toMulAction h g

/-- Characterization of equality in `CosetAutQuot φ`. -/
theorem cosetAutProj_eq_iff {H G : Type*} [Group H] [Group G] (φ : H →* MulAut G)
    {x y : G} :
    cosetAutProj φ x = cosetAutProj φ y ↔ ∃ h : H, φ h y = x :=
  @cosetProj_eq_iff H G _ (mulDistribMulActionCompHom φ).toMulAction x y

/-- Only `1 : G` maps to the identity coset in `CosetAutQuot φ`. -/
@[simp]
theorem cosetAutProj_eq_one_iff {H G : Type*} [Group H] [Group G] (φ : H →* MulAut G)
    {g : G} :
    cosetAutProj φ g = cosetAutProj φ 1 ↔ g = 1 :=
  @cosetProj_eq_one_iff H G _ _ (mulDistribMulActionCompHom φ) g

/-- Induction principle on `CosetAutQuot φ` via `cosetAutProj φ`. -/
theorem cosetAutQuot_induction {H G : Type*} [Group H] [Group G] (φ : H →* MulAut G)
    {motive : CosetAutQuot φ → Prop}
    (h : ∀ g : G, motive (cosetAutProj φ g)) (x : CosetAutQuot φ) : motive x :=
  @cosetProj_induction H G _ (mulDistribMulActionCompHom φ).toMulAction motive h x

/-- Binary induction principle on `CosetAutQuot φ` via `cosetAutProj φ`. -/
theorem cosetAutQuot_induction₂ {H G : Type*} [Group H] [Group G] (φ : H →* MulAut G)
    {motive : CosetAutQuot φ → CosetAutQuot φ → Prop}
    (h : ∀ u v : G, motive (cosetAutProj φ u) (cosetAutProj φ v))
    (x y : CosetAutQuot φ) : motive x y :=
  @cosetProj_induction₂ H G _ (mulDistribMulActionCompHom φ).toMulAction motive h x y

/-- Buchstaber's canonical `(Fintype.card H)`-valued group instance on `CosetAutQuot φ` for a
homomorphism `φ : H →* MulAut G` from a finite group `H`. -/
noncomputable instance instNValuedGroupCosetAutQuot {H G : Type*} [Group H] [Fintype H] [Group G]
    (φ : H →* MulAut G) : NValuedGroup (CosetAutQuot φ) (Fintype.card H) :=
  @cosetNValuedGroup H G _ _ (mulDistribMulActionCompHom φ) _

/-- The unit element of `CosetAutQuot φ` is `cosetAutProj φ 1`. -/
@[simp]
theorem cosetAutQuot_one {H G : Type*} [Group H] [Fintype H] [Group G] (φ : H →* MulAut G) :
    one (X := CosetAutQuot φ) (Fintype.card H) = cosetAutProj φ 1 := by
  rfl

/-- Inversion in `CosetAutQuot φ` is induced by inversion on `G`. -/
@[simp]
theorem cosetAutQuot_nvInv {H G : Type*} [Group H] [Fintype H] [Group G] (φ : H →* MulAut G)
    (g : G) :
    nvInv (X := CosetAutQuot φ) (Fintype.card H) (cosetAutProj φ g) = cosetAutProj φ g⁻¹ := by
  rfl

/-- Multiplication formula in `CosetAutQuot φ` on representatives. -/
theorem cosetAutQuot_nvMul {H G : Type*} [Group H] [Fintype H] [Group G] (φ : H →* MulAut G)
    (u v : G) :
    nvMul (n := Fintype.card H) (cosetAutProj φ u) (cosetAutProj φ v) =
      Sym.mk ((Finset.univ : Finset H).val.map fun h ↦ cosetAutProj φ (u * φ h v))
        (by rw [Multiset.card_map, Finset.card_val, Finset.card_univ]) := by
  rfl

/-- Membership in `nvMul` on `CosetAutQuot φ`. -/
theorem mem_cosetAutQuot_nvMul {H G : Type*} [Group H] [Fintype H] [Group G]
    (φ : H →* MulAut G) {u v : G} {z : CosetAutQuot φ} :
    z ∈ nvMul (n := Fintype.card H) (cosetAutProj φ u) (cosetAutProj φ v) ↔
      ∃ h : H, cosetAutProj φ (u * φ h v) = z := by
  rw [cosetAutQuot_nvMul, Sym.mem_mk, Multiset.mem_map]
  simp

/-- Characterization of `nvPow` in `CosetAutQuot φ`. -/
theorem mem_cosetAutQuot_nvPow {H G : Type*} [Group H] [Fintype H] [Group G]
    (φ : H →* MulAut G) (g : G) (k : ℕ) (z : CosetAutQuot φ) :
    z ∈ nvPow (n := Fintype.card H) (cosetAutProj φ g) k ↔
      ∃ hs : Fin k → H, z = cosetAutProj φ (List.ofFn fun i ↦ φ (hs i) g).prod :=
  @mem_cosetNValuedGroup_nvPow H G _ _ _ (mulDistribMulActionCompHom φ) g k z

/-- Positive-power characterization of `nvPow` in `CosetAutQuot φ` with leading factor `1`. -/
theorem mem_cosetAutQuot_nvPow_succ {H G : Type*} [Group H] [Fintype H] [Group G]
    (φ : H →* MulAut G) (g : G) (k : ℕ) (z : CosetAutQuot φ) :
    z ∈ nvPow (n := Fintype.card H) (cosetAutProj φ g) (k + 1) ↔
      ∃ hs : Fin (k + 1) → H,
        hs 0 = 1 ∧ z = cosetAutProj φ (List.ofFn fun i ↦ φ (hs i) g).prod :=
  @mem_cosetNValuedGroup_nvPow_succ H G _ _ _ (mulDistribMulActionCompHom φ) g k z

/-- Cyclicity criterion for `CosetAutQuot φ`. -/
theorem cosetAutQuot_isCyclic_of_forall_exists {H G : Type*} [Group H] [Fintype H] [Group G]
    (φ : H →* MulAut G) (g : G)
    (hgen : ∀ y : G, ∃ k : ℕ, 0 < k ∧
      ∃ hs : Fin k → H,
        cosetAutProj φ y = cosetAutProj φ (List.ofFn fun i ↦ φ (hs i) g).prod) :
    IsCyclic (CosetAutQuot φ) (Fintype.card H) :=
  @cosetNValuedGroup_isCyclic_of_forall_exists H G _ _ _ (mulDistribMulActionCompHom φ) g hgen

/-- An automorphism `α : MulAut G` of order dividing `n` (`α ^ n = 1` with `n ≠ 0`) induces a
group homomorphism `Multiplicative (Fin n) →* MulAut G` sending `ofAdd i` to `α ^ i.val`. -/
def multiplicativeFinAutHom {G : Type*} [Group G] (α : MulAut G) (n : ℕ) [NeZero n]
    (hα : α ^ n = 1) : Multiplicative (Fin n) →* MulAut G where
  toFun k := α ^ k.toAdd.val
  map_one' := by simp
  map_mul' k₁ k₂ := by
    have hval : (k₁ * k₂).toAdd.val = (k₁.toAdd.val + k₂.toAdd.val) % n := rfl
    rw [hval, ← pow_add]
    have hdiv : α ^ (k₁.toAdd.val + k₂.toAdd.val) =
        α ^ (n * ((k₁.toAdd.val + k₂.toAdd.val) / n) +
          (k₁.toAdd.val + k₂.toAdd.val) % n) := by
      rw [Nat.div_add_mod]
    rw [hdiv, pow_add, pow_mul, hα, one_pow, one_mul]

/-- Evaluation of `multiplicativeFinAutHom α n hα` on `Multiplicative.ofAdd i`. -/
@[simp]
theorem multiplicativeFinAutHom_apply {G : Type*} [Group G] (α : MulAut G) (n : ℕ) [NeZero n]
    (hα : α ^ n = 1) (i : Fin n) :
    multiplicativeFinAutHom α n hα (Multiplicative.ofAdd i) = α ^ i.val := by
  rfl

/-- Buchstaber's coset group attached directly to a finite subgroup `K : Subgroup (MulAut G)`. -/
theorem subgroupMulAut_cosetNValuedGroup_one {G : Type*} [Group G]
    (K : Subgroup (MulAut G)) [Fintype K] :
    (cosetNValuedGroup K G).one = cosetProj K G 1 := by
  rfl

end AutHomCoset

section Functoriality

/-- An `H`-equivariant group homomorphism `f : G₁ →* G₂` descends to a homomorphism of
`(Fintype.card H)`-valued coset groups. -/
noncomputable def cosetHomOfEquivariant {H G₁ G₂ : Type*} [Group H] [Fintype H]
    [Group G₁] [Group G₂] [MulDistribMulAction H G₁] [MulDistribMulAction H G₂]
    (f : G₁ →* G₂) (hf : ∀ (h : H) (g : G₁), f (h • g) = h • f g) :
    @NValuedGroupHom (CosetSpace H G₁) (CosetSpace H G₂) (Fintype.card H)
      (cosetNValuedGroup H G₁) (cosetNValuedGroup H G₂) :=
  @NValuedGroupHom.mk (CosetSpace H G₁) (CosetSpace H G₂) (Fintype.card H)
    (cosetNValuedGroup H G₁) (cosetNValuedGroup H G₂)
    (Quotient.map' f fun u₁ u₂ hu ↦ by
      obtain ⟨h, hh⟩ := hu
      exact ⟨h, by dsimp only at hh ⊢; rw [← hh, hf]⟩)
    (by
      change cosetProj H G₂ (f 1) = cosetProj H G₂ 1
      rw [f.map_one])
    (fun x ↦ by
      induction x using cosetProj_induction with | h g =>
      change cosetProj H G₂ (f g⁻¹) = cosetProj H G₂ (f g)⁻¹
      rw [f.map_inv])
    (fun x y ↦ by
      induction x using cosetProj_induction with | h u =>
      induction y using cosetProj_induction with | h v =>
      apply Sym.ext
      change ((Finset.univ : Finset H).val.map
          fun h ↦ cosetProj H G₂ (f u * (h • f v))) =
        ((Finset.univ : Finset H).val.map
          fun h ↦ cosetProj H G₁ (u * (h • v))).map
          (Quotient.map' f fun u₁ u₂ hu ↦ by
            obtain ⟨h, hh⟩ := hu
            exact ⟨h, by dsimp only at hh ⊢; rw [← hh, hf]⟩)
      rw [Multiset.map_map]
      refine Multiset.map_congr rfl fun h _ ↦ ?_
      change cosetProj H G₂ (f u * (h • f v)) = cosetProj H G₂ (f (u * (h • v)))
      rw [f.map_mul, hf])

/-- Evaluation of `cosetHomOfEquivariant` on `cosetProj`. -/
@[simp]
theorem cosetHomOfEquivariant_apply {H G₁ G₂ : Type*} [Group H] [Fintype H]
    [Group G₁] [Group G₂] [MulDistribMulAction H G₁] [MulDistribMulAction H G₂]
    (f : G₁ →* G₂) (hf : ∀ (h : H) (g : G₁), f (h • g) = h • f g) (g : G₁) :
    cosetHomOfEquivariant f hf (cosetProj H G₁ g) = cosetProj H G₂ (f g) := by
  rfl

/-- An `H`-equivariant group isomorphism `e : G₁ ≃* G₂` descends to an isomorphism of
`(Fintype.card H)`-valued coset groups. -/
noncomputable def cosetEquivOfEquivariant {H G₁ G₂ : Type*} [Group H] [Fintype H]
    [Group G₁] [Group G₂] [MulDistribMulAction H G₁] [MulDistribMulAction H G₂]
    (e : G₁ ≃* G₂) (he : ∀ (h : H) (g : G₁), e (h • g) = h • e g) :
    @NValuedGroupEquiv (CosetSpace H G₁) (CosetSpace H G₂) (Fintype.card H)
      (cosetNValuedGroup H G₁) (cosetNValuedGroup H G₂) :=
  have he_symm : ∀ (h : H) (y : G₂), e.symm (h • y) = h • e.symm y := fun h y ↦ by
    apply e.injective
    rw [e.apply_symm_apply, he, e.apply_symm_apply]
  @NValuedGroupEquiv.mk (CosetSpace H G₁) (CosetSpace H G₂) (Fintype.card H)
    (cosetNValuedGroup H G₁) (cosetNValuedGroup H G₂)
    { toFun := cosetHomOfEquivariant e.toMonoidHom he
      invFun := cosetHomOfEquivariant e.symm.toMonoidHom he_symm
      left_inv := fun x ↦ by
        induction x using cosetProj_induction with | h g =>
        change cosetProj H G₁ (e.symm (e g)) = cosetProj H G₁ g
        simp
      right_inv := fun y ↦ by
        induction y using cosetProj_induction with | h g =>
        change cosetProj H G₂ (e (e.symm g)) = cosetProj H G₂ g
        simp }
    (@NValuedGroupHom.map_one' _ _ _ (cosetNValuedGroup H G₁) (cosetNValuedGroup H G₂)
      (cosetHomOfEquivariant e.toMonoidHom he))
    (@NValuedGroupHom.map_nvInv' _ _ _ (cosetNValuedGroup H G₁) (cosetNValuedGroup H G₂)
      (cosetHomOfEquivariant e.toMonoidHom he))
    (@NValuedGroupHom.map_nvMul' _ _ _ (cosetNValuedGroup H G₁) (cosetNValuedGroup H G₂)
      (cosetHomOfEquivariant e.toMonoidHom he))

/-- Evaluation of `cosetEquivOfEquivariant` on `cosetProj`. -/
@[simp]
theorem cosetEquivOfEquivariant_apply {H G₁ G₂ : Type*} [Group H] [Fintype H]
    [Group G₁] [Group G₂] [MulDistribMulAction H G₁] [MulDistribMulAction H G₂]
    (e : G₁ ≃* G₂) (he : ∀ (h : H) (g : G₁), e (h • g) = h • e g) (g : G₁) :
    cosetEquivOfEquivariant e he (cosetProj H G₁ g) = cosetProj H G₂ (e g) := by
  rfl

end Functoriality

section Witnesses

/-- Inversion automorphism `g ↦ g⁻¹` on an abelian group `G`. -/
def commInvAut (G : Type*) [CommGroup G] : MulAut G where
  toFun g := g⁻¹
  invFun g := g⁻¹
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' := mul_inv

/-- Evaluation of `commInvAut`. -/
@[simp]
theorem commInvAut_apply {G : Type*} [CommGroup G] (g : G) :
    commInvAut G g = g⁻¹ := by
  rfl

/-- `commInvAut G` has order dividing `2`. -/
@[simp]
theorem commInvAut_sq (G : Type*) [CommGroup G] :
    commInvAut G ^ 2 = 1 := by
  ext g
  simp [pow_two, MulAut.mul_apply]

/-- The homomorphism `Multiplicative (Fin 2) →* MulAut (Multiplicative ℤ)` acting by inversion. -/
def multIntInvActionHom : Multiplicative (Fin 2) →* MulAut (Multiplicative ℤ) :=
  multiplicativeFinAutHom (commInvAut (Multiplicative ℤ)) 2 (commInvAut_sq (Multiplicative ℤ))

/-- Evaluation of `multIntInvActionHom` at `Multiplicative.ofAdd i`. -/
@[simp]
theorem multIntInvActionHom_apply (i : Fin 2) :
    multIntInvActionHom (Multiplicative.ofAdd i) = commInvAut (Multiplicative ℤ) ^ i.val := by
  rfl

/-- Canonical absolute-value map on `CosetAutQuot multIntInvActionHom`. -/
def cosetIntAbs : CosetAutQuot multIntInvActionHom → ℕ :=
  Quotient.lift (fun g : Multiplicative ℤ ↦ g.toAdd.natAbs) fun g₁ g₂ ⟨h, hh⟩ ↦ by
    dsimp only at hh
    rw [← hh]
    have hcases : h = Multiplicative.ofAdd 0 ∨ h = Multiplicative.ofAdd 1 := by
      rcases h with ⟨k, hk⟩
      have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with rfl | rfl
    · simp
    · have h1 : multIntInvActionHom (Multiplicative.ofAdd 1) g₂ = g₂⁻¹ := by
        simp [multIntInvActionHom_apply]
      change (multIntInvActionHom (Multiplicative.ofAdd 1) g₂).toAdd.natAbs = g₂.toAdd.natAbs
      rw [h1, toAdd_inv, Int.natAbs_neg]

/-- Evaluation of `cosetIntAbs` on `cosetAutProj multIntInvActionHom g`. -/
@[simp]
theorem cosetIntAbs_proj (g : Multiplicative ℤ) :
    cosetIntAbs (cosetAutProj multIntInvActionHom g) = g.toAdd.natAbs := by
  rfl

/-- The 2-valued coset group on `CosetAutQuot multIntInvActionHom` (obtained from `Multiplicative ℤ`
modulo inversion) is isomorphic to `NValuedGroup.natTwoValued`. -/
noncomputable def cosetIntEquivNatTwoValued :
    @NValuedGroupEquiv (CosetAutQuot multIntInvActionHom) ℕ 2
      (ofArityEq (by simp : Fintype.card (Multiplicative (Fin 2)) = 2)
        (instNValuedGroupCosetAutQuot multIntInvActionHom))
      natTwoValued :=
  @NValuedGroupEquiv.mk (CosetAutQuot multIntInvActionHom) ℕ 2
    (ofArityEq (by simp : Fintype.card (Multiplicative (Fin 2)) = 2)
      (instNValuedGroupCosetAutQuot multIntInvActionHom))
    natTwoValued
    { toFun := cosetIntAbs
      invFun := fun n ↦ cosetAutProj multIntInvActionHom (Multiplicative.ofAdd (n : ℤ))
      left_inv := fun x ↦ by
        induction x using cosetAutQuot_induction with | h g =>
        change cosetAutProj multIntInvActionHom (Multiplicative.ofAdd (g.toAdd.natAbs : ℤ)) =
          cosetAutProj multIntInvActionHom g
        rcases Int.natAbs_eq g.toAdd with hpos | hneg
        · have hg : Multiplicative.ofAdd (g.toAdd.natAbs : ℤ) = g := by
            apply Multiplicative.toAdd.injective
            exact hpos.symm
          rw [hg]
        · refine (cosetAutProj_eq_iff multIntInvActionHom).2 ⟨Multiplicative.ofAdd 1, ?_⟩
          apply Multiplicative.toAdd.injective
          have h1 : (multIntInvActionHom (Multiplicative.ofAdd 1) g).toAdd = -g.toAdd := by
            simp [multIntInvActionHom_apply, toAdd_inv]
          rw [h1]
          change -(g.toAdd) = (g.toAdd.natAbs : ℤ)
          omega
      right_inv := fun n ↦ by
        change (Multiplicative.ofAdd (n : ℤ)).toAdd.natAbs = n
        simp }
    (by
      change (Multiplicative.ofAdd (0 : ℤ)).toAdd.natAbs = 0
      simp)
    (fun x ↦ by
      induction x using cosetAutQuot_induction with | h g =>
      change (g⁻¹).toAdd.natAbs = g.toAdd.natAbs
      simp [toAdd_inv])
    (fun x y ↦ by
      induction x using cosetAutQuot_induction with | h u =>
      induction y using cosetAutQuot_induction with | h v =>
      apply Sym.ext
      change (((u.toAdd.natAbs + v.toAdd.natAbs) ::ₘ
          Int.natAbs ((u.toAdd.natAbs : ℤ) - v.toAdd.natAbs) ::ₘ 0) : Multiset ℕ) =
        (((Finset.univ : Finset (Multiplicative (Fin 2))).val.map
          fun h ↦ cosetAutProj multIntInvActionHom (u * multIntInvActionHom h v)).map
            cosetIntAbs)
      rw [Multiset.map_map]
      have huniv : (Finset.univ : Finset (Multiplicative (Fin 2))).val =
          (Multiplicative.ofAdd (0 : Fin 2)) ::ₘ (Multiplicative.ofAdd (1 : Fin 2)) ::ₘ 0 := by
        decide
      rw [huniv, Multiset.map_cons, Multiset.map_cons, Multiset.map_zero]
      have h0 : cosetIntAbs (cosetAutProj multIntInvActionHom
          (u * multIntInvActionHom (Multiplicative.ofAdd 0) v)) =
          (u.toAdd + v.toAdd).natAbs := by
        simp [toAdd_mul]
      have h1 : cosetIntAbs (cosetAutProj multIntInvActionHom
          (u * multIntInvActionHom (Multiplicative.ofAdd 1) v)) =
          (u.toAdd - v.toAdd).natAbs := by
        simp [toAdd_mul, toAdd_inv, sub_eq_add_neg]
      change (u.toAdd.natAbs + v.toAdd.natAbs) ::ₘ
          Int.natAbs ((u.toAdd.natAbs : ℤ) - v.toAdd.natAbs) ::ₘ 0 =
        cosetIntAbs (cosetAutProj multIntInvActionHom
          (u * multIntInvActionHom (Multiplicative.ofAdd 0) v)) ::ₘ
        cosetIntAbs (cosetAutProj multIntInvActionHom
          (u * multIntInvActionHom (Multiplicative.ofAdd 1) v)) ::ₘ 0
      rw [h0, h1]
      rcases Int.le_total u.toAdd 0 with hu | hu <;> rcases Int.le_total v.toAdd 0 with hv | hv
      · have ha : u.toAdd.natAbs + v.toAdd.natAbs = (u.toAdd + v.toAdd).natAbs := by omega
        have hb : Int.natAbs ((u.toAdd.natAbs : ℤ) - v.toAdd.natAbs) =
            (u.toAdd - v.toAdd).natAbs := by omega
        rw [ha, hb]
      · have ha : u.toAdd.natAbs + v.toAdd.natAbs = (u.toAdd - v.toAdd).natAbs := by omega
        have hb : Int.natAbs ((u.toAdd.natAbs : ℤ) - v.toAdd.natAbs) =
            (u.toAdd + v.toAdd).natAbs := by omega
        rw [ha, hb, Multiset.cons_swap]
      · have ha : u.toAdd.natAbs + v.toAdd.natAbs = (u.toAdd - v.toAdd).natAbs := by omega
        have hb : Int.natAbs ((u.toAdd.natAbs : ℤ) - v.toAdd.natAbs) =
            (u.toAdd + v.toAdd).natAbs := by omega
        rw [ha, hb, Multiset.cons_swap]
      · have ha : u.toAdd.natAbs + v.toAdd.natAbs = (u.toAdd + v.toAdd).natAbs := by omega
        have hb : Int.natAbs ((u.toAdd.natAbs : ℤ) - v.toAdd.natAbs) =
            (u.toAdd - v.toAdd).natAbs := by omega
        rw [ha, hb])

/-- The coset group `CosetAutQuot multIntInvActionHom` is cyclic. -/
theorem cosetInt_isCyclic :
    IsCyclic (CosetAutQuot multIntInvActionHom) (Fintype.card (Multiplicative (Fin 2))) := by
  rw [← isCyclic_ofArityEq_iff (by simp : Fintype.card (Multiplicative (Fin 2)) = 2)
    (instNValuedGroupCosetAutQuot _)]
  exact (@isCyclic_congr (CosetAutQuot multIntInvActionHom) ℕ 2
    (ofArityEq (by simp : Fintype.card (Multiplicative (Fin 2)) = 2)
      (instNValuedGroupCosetAutQuot multIntInvActionHom))
    natTwoValued cosetIntEquivNatTwoValued).2 natTwoValued_isCyclic

/-- Non-degeneracy of `CosetAutQuot multIntInvActionHom`: the product of the cosets of `3` and `5`
contains the two distinct cosets `8` and `2`. -/
theorem cosetInt_nontrivial_mul :
    let x := cosetAutProj multIntInvActionHom (Multiplicative.ofAdd 3)
    let y := cosetAutProj multIntInvActionHom (Multiplicative.ofAdd 5)
    let z₁ := cosetAutProj multIntInvActionHom (Multiplicative.ofAdd 8)
    let z₂ := cosetAutProj multIntInvActionHom (Multiplicative.ofAdd 2)
    z₁ ≠ z₂ ∧ z₁ ∈ nvMul (n := Fintype.card (Multiplicative (Fin 2))) x y ∧
      z₂ ∈ nvMul (n := Fintype.card (Multiplicative (Fin 2))) x y := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    rw [cosetAutProj_eq_iff] at h
    obtain ⟨h, hh⟩ := h
    have hh' : (multIntInvActionHom h (Multiplicative.ofAdd 2)).toAdd = (8 : ℤ) :=
      congrArg Multiplicative.toAdd hh
    have hcases : h = Multiplicative.ofAdd 0 ∨ h = Multiplicative.ofAdd 1 := by
      rcases h with ⟨k, hk⟩
      have hk2 : k = 0 ∨ k = 1 := by omega
      rcases hk2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hcases with rfl | rfl
    · simp at hh'
    · simp [toAdd_inv] at hh'
  · rw [mem_cosetAutQuot_nvMul]
    exact ⟨Multiplicative.ofAdd 0, rfl⟩
  · rw [mem_cosetAutQuot_nvMul]
    refine ⟨Multiplicative.ofAdd 1, (cosetAutProj_eq_iff multIntInvActionHom).2
      ⟨Multiplicative.ofAdd 1, ?_⟩⟩
    apply Multiplicative.toAdd.injective
    simp [toAdd_mul, toAdd_inv]

/-- Conjugation by the transposition `Equiv.swap 0 1` defines an order-2 automorphism action of
`Multiplicative (Fin 2)` on the non-abelian finite group `Equiv.Perm (Fin 3)`. -/
def permFin3ConjActionHom :
    Multiplicative (Fin 2) →* MulAut (Equiv.Perm (Fin 3)) :=
  multiplicativeFinAutHom (MulAut.conj (Equiv.swap (0 : Fin 3) 1)) 2 (by
    ext σ i
    simp [pow_two, MulAut.mul_apply, MulAut.conj_apply])

/-- Non-degenerate 2-valued coset group witness on the non-abelian finite group `Equiv.Perm (Fin 3)`
where the product of `(1 2)` and `(0 1 2)` contains two distinct cosets. -/
theorem cosetPermFin3_nontrivial_mul :
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let τ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
    let x := cosetAutProj permFin3ConjActionHom σ
    let y := cosetAutProj permFin3ConjActionHom τ
    ∃ z₁ z₂ : CosetAutQuot permFin3ConjActionHom,
      z₁ ≠ z₂ ∧ z₁ ∈ nvMul (n := Fintype.card (Multiplicative (Fin 2))) x y ∧
        z₂ ∈ nvMul (n := Fintype.card (Multiplicative (Fin 2))) x y := by
  intro σ τ x y
  let w₂ := σ * permFin3ConjActionHom (Multiplicative.ofAdd 1) τ
  refine ⟨cosetAutProj permFin3ConjActionHom (σ * τ),
    cosetAutProj permFin3ConjActionHom w₂, ?_, ?_, ?_⟩
  · intro h
    rw [cosetAutProj_eq_iff] at h
    obtain ⟨⟨k, hk⟩, hk_eq⟩ := h
    have hk2 : k = 0 ∨ k = 1 := by omega
    rcases hk2 with rfl | rfl
    · have h0 : (permFin3ConjActionHom (Multiplicative.ofAdd 0) w₂) 0 = (σ * τ) 0 :=
        congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hk_eq
      revert h0
      decide
    · have h0 : (permFin3ConjActionHom (Multiplicative.ofAdd 1) w₂) 0 = (σ * τ) 0 :=
        congrArg (fun p : Equiv.Perm (Fin 3) ↦ p 0) hk_eq
      revert h0
      decide
  · rw [mem_cosetAutQuot_nvMul]
    exact ⟨Multiplicative.ofAdd 0, rfl⟩
  · rw [mem_cosetAutQuot_nvMul]
    exact ⟨Multiplicative.ofAdd 1, rfl⟩

end Witnesses

end PaperLib.Group.NValuedGroup
