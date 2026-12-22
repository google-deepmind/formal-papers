module

public import PaperLib.Algebra.Group.InverseSemigroup
public import Mathlib.Algebra.PresentedMonoid.Basic
public import Mathlib.Basic.PEquiv
public import TauCeti.GroupTheory.Perm.Coxeter

/-!
# The Symmetric Inverse Monoid $\mathcal{I}_n$: Algebraic API and Presentations

This module formalizes the finite symmetric inverse monoid $\mathcal{I}_n$
(`PaperLib.SymmetricInverseMonoid`) of partial bijections on $\mathbf{n} = \{0, \dots, n - 1\}$
under left-to-right relational composition, together with the Gilbert–East presentation
($n \ge 0$) and Popova's minimal-generator presentation ($n \ge 1$).

## Main definitions

- `PaperLib.SymmetricInverseMonoid`, `PaperLib.SymmetricInverseMonoid.dom`,
  `PaperLib.SymmetricInverseMonoid.ran`, `PaperLib.SymmetricInverseMonoid.partialId`,
  `PaperLib.SymmetricInverseMonoid.ofPerm`, `PaperLib.SymmetricInverseMonoid.sGen`,
  `PaperLib.SymmetricInverseMonoid.eGen`.
- `PaperLib.SymmInvGen`, `PaperLib.symmInvEval`, `PaperLib.SymmInvRel`, `PaperLib.symmInvRels`,
  `PaperLib.SymmetricInverseMonoid.presentedMulEquiv`.
- `PaperLib.PopovaGen`, `PaperLib.popovaEval`, `PaperLib.PopovaRel`, `PaperLib.popovaRels`,
  `PaperLib.SymmetricInverseMonoid.popovaMulEquiv`.

## Main results

- `PaperLib.SymmetricInverseMonoid.instInverseSemigroup`,
  `PaperLib.SymmetricInverseMonoid.isUnit_iff_dom_eq_univ`.
- `PaperLib.SymmetricInverseMonoid.surjective_lift_symmInvEval`,
  `PaperLib.SymmetricInverseMonoid.lift_symmInvEval_eq_iff`: Gilbert–East presentation of
  $\mathcal{I}_n$ ($n \ge 0$).
- `PaperLib.SymmetricInverseMonoid.surjective_lift_popovaEval`,
  `PaperLib.SymmetricInverseMonoid.lift_popovaEval_eq_iff`: Popova's minimal-generator
  presentation of $\mathcal{I}_n$ ($n \ge 1$).

## References

- S. L. Lipscomb, *Symmetric Inverse Semigroups*, Math. Surveys Monogr. 46, AMS, 1996,
  doi:10.1090/surv/046.
- J. M. Howie, *Fundamentals of Semigroup Theory*, Oxford Univ. Press, 1995,
  doi:10.1093/oso/9780198511946.001.0001.
- J. East, *A presentation of the singular part of the symmetric inverse monoid*, Comm. Algebra
  **34** (2006), 1671–1689, doi:10.1080/00927870500542689.
- L. M. Popova, *Defining relations in certain semigroups of partial transformations of a finite
  set*, Leningrad. Gos. Ped. Inst. Uchen. Zap. **218** (1961), 191–212.
-/

public section

namespace PaperLib

open TauCeti TauCeti.BraidGroup

/-! ### 1. Carrier and Algebraic API of `SymmetricInverseMonoid` -/

/-- The finite symmetric inverse monoid $\mathcal{I}_n$ of partial bijections on `Fin n` under
left-to-right relational composition `PEquiv.trans`. -/
@[ext] structure SymmetricInverseMonoid (n : ℕ) where
  /-- The underlying partial equivalence on `Fin n`. -/
  toPEquiv : Fin n ≃. Fin n

namespace SymmetricInverseMonoid
section Basic
variable {n : ℕ}

/-- Relational left-to-right multiplication `(α * β).toPEquiv = α.toPEquiv.trans β.toPEquiv`. -/
instance instMul : Mul (SymmetricInverseMonoid n) := ⟨fun α β ↦ ⟨α.toPEquiv.trans β.toPEquiv⟩⟩

@[simp, grind =] lemma toPEquiv_mul (α β : SymmetricInverseMonoid n) :
    (α * β).toPEquiv = α.toPEquiv.trans β.toPEquiv := rfl

@[grind =] theorem mem_toPEquiv_mul_iff {α β : SymmetricInverseMonoid n} {x z : Fin n} :
    z ∈ (α * β).toPEquiv x ↔ ∃ y : Fin n, y ∈ α.toPEquiv x ∧ z ∈ β.toPEquiv y :=
  PEquiv.mem_trans α.toPEquiv β.toPEquiv x z

/-- Identity partial bijection `PEquiv.refl (Fin n)` on `Fin n`. -/
instance instOne : One (SymmetricInverseMonoid n) := ⟨⟨PEquiv.refl (Fin n)⟩⟩

@[simp, grind =] lemma toPEquiv_one : (1 : SymmetricInverseMonoid n).toPEquiv = .refl (Fin n) := rfl

/-- Inverse partial bijection `(star α).toPEquiv = α.toPEquiv.symm`. -/
instance instStar : Star (SymmetricInverseMonoid n) := ⟨fun α ↦ ⟨α.toPEquiv.symm⟩⟩

@[simp, grind =] lemma toPEquiv_star (α : SymmetricInverseMonoid n) :
    (star α).toPEquiv = α.toPEquiv.symm := rfl

/-- Monoid structure on `SymmetricInverseMonoid n` under left-to-right composition. -/
instance instMonoid : Monoid (SymmetricInverseMonoid n) where
  mul_assoc _ _ _ := SymmetricInverseMonoid.ext (PEquiv.trans_assoc _ _ _)
  one_mul _ := SymmetricInverseMonoid.ext (PEquiv.refl_trans _)
  mul_one _ := SymmetricInverseMonoid.ext (PEquiv.trans_refl _)

/-- Involutivity of partial bijection inversion on `SymmetricInverseMonoid n`. -/
instance instInvolutiveStar : InvolutiveStar (SymmetricInverseMonoid n) :=
  ⟨fun _ ↦ SymmetricInverseMonoid.ext (PEquiv.symm_symm _)⟩

/-- Contravariance of partial bijection inversion over left-to-right multiplication. -/
instance instStarMul : StarMul (SymmetricInverseMonoid n) :=
  ⟨fun _ _ ↦ SymmetricInverseMonoid.ext (PEquiv.symm_trans_rev _ _)⟩

/-- Extensionality for `SymmetricInverseMonoid n` via graph membership. -/
lemma ext_mem_iff {α β : SymmetricInverseMonoid n}
    (h : ∀ x y : Fin n, y ∈ α.toPEquiv x ↔ y ∈ β.toPEquiv x) : α = β :=
  SymmetricInverseMonoid.ext (PEquiv.ext fun x ↦ Option.ext fun y ↦ h x y)

/-- Decidable equality on `SymmetricInverseMonoid n` via pointwise evaluation on `Fin n`. -/
instance instDecidableEq : DecidableEq (SymmetricInverseMonoid n) := fun α β ↦
  decidable_of_iff (∀ x : Fin n, α.toPEquiv x = β.toPEquiv x)
    ⟨fun h ↦ SymmetricInverseMonoid.ext (PEquiv.ext h), fun h x ↦ congrArg (·.toPEquiv x) h⟩

/-- Finite type structure on `SymmetricInverseMonoid n`. -/
instance instFintype : Fintype (SymmetricInverseMonoid n) :=
  Fintype.ofEquiv {p : (Fin n → Option (Fin n)) × (Fin n → Option (Fin n)) //
      ∀ a b : Fin n, p.2 b = some a ↔ p.1 a = some b}
    ⟨fun p ↦ ⟨⟨p.val.1, p.val.2, p.property⟩⟩, fun α ↦ ⟨(α.toPEquiv.toFun, α.toPEquiv.invFun),
      α.toPEquiv.inv⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma idempotent_mul_sub {e g : SymmetricInverseMonoid n}
    (he : ∀ x y, y ∈ e.toPEquiv x → y = x) (hg : ∀ x y, y ∈ g.toPEquiv x → y = x) {x y : Fin n} :
    (∃ z, z ∈ e.toPEquiv x ∧ y ∈ g.toPEquiv z) → ∃ z, z ∈ g.toPEquiv x ∧ y ∈ e.toPEquiv z := by
  rintro ⟨z, hze, hzg⟩; obtain rfl := he x z hze; obtain rfl := hg _ y hzg; exact ⟨_, hzg, hze⟩

private lemma eq_of_idempotent {e : SymmetricInverseMonoid n}
    (he : e ∈ InverseSemigroup.idempotents (SymmetricInverseMonoid n)) {x y : Fin n}
    (hy : y ∈ e.toPEquiv x) : y = x := by
  rcases mem_toPEquiv_mul_iff.mp ((InverseSemigroup.mem_idempotents_iff.mp he) ▸ hy) with
    ⟨z, hz, hyz⟩
  exact Option.some.inj (hz.symm.trans hy) ▸ e.toPEquiv.inj hyz hy

/-- Inverse semigroup structure on `SymmetricInverseMonoid n`. -/
instance instInverseSemigroup : InverseSemigroup (SymmetricInverseMonoid n) where
  mul_star_mul_self α := ext_mem_iff fun x y ↦ by
    simp only [toPEquiv_mul, toPEquiv_star, PEquiv.mem_trans, PEquiv.mem_iff_mem]
    exact ⟨fun ⟨_, ⟨_, hw, hzw⟩, hyz⟩ ↦ α.toPEquiv.inj hzw hw ▸ hyz, fun hy ↦ ⟨x, ⟨y, hy, hy⟩, hy⟩⟩
  comm_of_idempotent {e g} he hg := ext_mem_iff fun _ _ ↦ by
    simp only [toPEquiv_mul, PEquiv.mem_trans]
    exact ⟨idempotent_mul_sub (fun _ _ ↦ eq_of_idempotent he) (fun _ _ ↦ eq_of_idempotent hg),
      idempotent_mul_sub (fun _ _ ↦ eq_of_idempotent hg) (fun _ _ ↦ eq_of_idempotent he)⟩

/-- Domain $\mathrm{dom}(\alpha) = \{x \in \mathrm{Fin}\,n \mid \alpha(x) \text{ is defined}\}$. -/
@[expose] def dom (α : SymmetricInverseMonoid n) : Set (Fin n) := {x | (α.toPEquiv x).isSome}

lemma dom_def (α : SymmetricInverseMonoid n) : α.dom = {x | (α.toPEquiv x).isSome} := rfl

@[grind =] theorem mem_dom_iff {α : SymmetricInverseMonoid n} {x : Fin n} :
    x ∈ α.dom ↔ ∃ y : Fin n, y ∈ α.toPEquiv x := by
  rw [dom_def, Set.mem_ofPred_eq, Option.isSome_iff_exists]; rfl

/-- Range of a partial bijection $\alpha \in \mathcal{I}_n$. -/
@[expose] def ran (α : SymmetricInverseMonoid n) : Set (Fin n) := {y | (α.toPEquiv.symm y).isSome}

lemma ran_def (α : SymmetricInverseMonoid n) : α.ran = {y | (α.toPEquiv.symm y).isSome} := rfl

@[grind =] theorem mem_ran_iff {α : SymmetricInverseMonoid n} {y : Fin n} :
    y ∈ α.ran ↔ ∃ x : Fin n, y ∈ α.toPEquiv x := by
  rw [ran_def, Set.mem_ofPred_eq, Option.isSome_iff_exists]
  exact exists_congr fun _ ↦ PEquiv.mem_iff_mem α.toPEquiv

@[simp, grind =] theorem dom_one : (1 : SymmetricInverseMonoid n).dom = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mem_dom_iff.mpr ⟨x, rfl⟩

@[simp, grind =] theorem ran_one : (1 : SymmetricInverseMonoid n).ran = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ mem_ran_iff.mpr ⟨y, rfl⟩

@[simp, grind =] theorem dom_star (α : SymmetricInverseMonoid n) : (star α).dom = α.ran :=
  Set.ext fun _ ↦ by simp only [mem_dom_iff, mem_ran_iff, toPEquiv_star, PEquiv.mem_iff_mem]

@[simp, grind =] theorem ran_star (α : SymmetricInverseMonoid n) : (star α).ran = α.dom := by
  rw [← dom_star, star_star]

/-- The domain of a product is contained in the domain of the left factor. -/
theorem dom_mul_subset (α β : SymmetricInverseMonoid n) : (α * β).dom ⊆ α.dom := fun _ hx ↦
  let ⟨_, hz⟩ := mem_dom_iff.mp hx; let ⟨y, hy, _⟩ := mem_toPEquiv_mul_iff.mp hz
  mem_dom_iff.mpr ⟨y, hy⟩

/-- The range of a product is contained in the range of the right factor. -/
theorem ran_mul_subset (α β : SymmetricInverseMonoid n) : (α * β).ran ⊆ β.ran := fun _ hz ↦
  let ⟨_, hx⟩ := mem_ran_iff.mp hz; let ⟨y, _, hyz⟩ := mem_toPEquiv_mul_iff.mp hx
  mem_ran_iff.mpr ⟨y, hyz⟩

/-- Partial identity $\mathrm{id}_A$ supported on $A \subseteq \mathrm{Fin}\,n$. -/
@[expose] noncomputable def partialId (A : Set (Fin n)) : SymmetricInverseMonoid n :=
  ⟨@PEquiv.ofSet (Fin n) A (Classical.decPred _)⟩

lemma partialId_def (A : Set (Fin n)) :
    partialId A = ⟨@PEquiv.ofSet (Fin n) A (Classical.decPred _)⟩ := rfl

@[grind =] theorem mem_toPEquiv_partialId_iff {A : Set (Fin n)} {x y : Fin n} :
    y ∈ (partialId A).toPEquiv x ↔ x ∈ A ∧ x = y := by
  rw [partialId_def, @PEquiv.mem_ofSet_iff (Fin n) A (Classical.decPred _)]
  exact ⟨fun ⟨hxy, hyA⟩ ↦ ⟨hxy ▸ hyA, hxy.symm⟩, fun ⟨hxA, hxy⟩ ↦ ⟨hxy.symm, hxy ▸ hxA⟩⟩

@[simp, grind =] theorem dom_partialId (A : Set (Fin n)) : (partialId A).dom = A :=
  Set.ext fun _ ↦ by simp only [mem_dom_iff, mem_toPEquiv_partialId_iff, exists_eq_right']

@[simp, grind =] theorem ran_partialId (A : Set (Fin n)) : (partialId A).ran = A :=
  Set.ext fun _ ↦ by simp only [mem_ran_iff, mem_toPEquiv_partialId_iff, exists_eq_right]

@[simp, grind =] theorem partialId_univ : partialId (Set.univ : Set (Fin n)) = 1 :=
  ext_mem_iff fun _ _ ↦ by rw [mem_toPEquiv_partialId_iff]; simp [Option.mem_def]

@[simp, grind =] theorem partialId_mul_partialId (A B : Set (Fin n)) :
    partialId A * partialId B = partialId (A ∩ B) := ext_mem_iff fun _ _ ↦ by
  simp only [mem_toPEquiv_mul_iff, mem_toPEquiv_partialId_iff, Set.mem_inter_iff]
  exact ⟨fun ⟨_, ⟨hxA, hxz⟩, hzB, hzy⟩ ↦ ⟨⟨hxA, hxz ▸ hzB⟩, hxz.trans hzy⟩,
    fun ⟨⟨hxA, hxB⟩, hxy⟩ ↦ ⟨_, ⟨hxA, rfl⟩, hxB, hxy⟩⟩

@[simp, grind =] theorem star_partialId (A : Set (Fin n)) : star (partialId A) = partialId A :=
  ext_mem_iff fun _ _ ↦ by
    simp only [toPEquiv_star, PEquiv.mem_iff_mem, mem_toPEquiv_partialId_iff]
    exact ⟨fun ⟨hyA, hyx⟩ ↦ ⟨hyx ▸ hyA, hyx.symm⟩, fun ⟨hxA, hxy⟩ ↦ ⟨hxy ▸ hxA, hxy.symm⟩⟩

@[simp, grind =] theorem mul_star_self_eq_partialId_dom (α : SymmetricInverseMonoid n) :
    α * star α = partialId α.dom := ext_mem_iff fun _ _ ↦ by
  simp only [mem_toPEquiv_mul_iff, toPEquiv_star, PEquiv.mem_iff_mem,
    mem_toPEquiv_partialId_iff, mem_dom_iff]
  exact ⟨fun ⟨z, hzx, hzy⟩ ↦ ⟨⟨z, hzx⟩, α.toPEquiv.inj hzx hzy⟩,
    fun ⟨⟨z, hzx⟩, hxy⟩ ↦ ⟨z, hzx, hxy ▸ hzx⟩⟩

@[simp, grind =] theorem star_mul_self_eq_partialId_ran (α : SymmetricInverseMonoid n) :
    star α * α = partialId α.ran := by
  simpa only [star_star, dom_star] using mul_star_self_eq_partialId_dom (star α)

/-- Canonical embedding of permutations into $\mathcal{I}_n$ (reversing multiplication order). -/
@[expose] def ofPerm (σ : Equiv.Perm (Fin n)) : SymmetricInverseMonoid n := ⟨σ.toPEquiv⟩

lemma ofPerm_def (σ : Equiv.Perm (Fin n)) : ofPerm σ = ⟨σ.toPEquiv⟩ := rfl

@[simp, grind =] lemma toPEquiv_ofPerm (σ : Equiv.Perm (Fin n)) :
    (ofPerm σ).toPEquiv = σ.toPEquiv := rfl

@[grind =] theorem mem_toPEquiv_ofPerm_iff {σ : Equiv.Perm (Fin n)} {x y : Fin n} :
    y ∈ (ofPerm σ).toPEquiv x ↔ y = σ x := by simp [Option.mem_def, eq_comm]

@[simp, grind =] theorem ofPerm_one : ofPerm (1 : Equiv.Perm (Fin n)) = 1 := rfl

/-- Contravariance of `ofPerm` with respect to left-to-right composition in $\mathcal{I}_n$. -/
theorem ofPerm_mul (σ τ : Equiv.Perm (Fin n)) : ofPerm (σ * τ) = ofPerm τ * ofPerm σ := rfl

@[simp, grind =] theorem ofPerm_inv (σ : Equiv.Perm (Fin n)) : ofPerm σ⁻¹ = star (ofPerm σ) := rfl

/-- Injectivity of the permutation embedding `ofPerm` into $\mathcal{I}_n$. -/
theorem ofPerm_injective : Function.Injective (@ofPerm n) := fun σ τ h ↦ Equiv.ext fun x ↦
  (mem_toPEquiv_ofPerm_iff (σ := τ)).mp (h ▸ (mem_toPEquiv_ofPerm_iff (σ := σ) (x := x)).mpr rfl)

@[simp, grind =] theorem dom_ofPerm (σ : Equiv.Perm (Fin n)) : (ofPerm σ).dom = Set.univ :=
  Set.eq_univ_of_forall fun x ↦ mem_dom_iff.mpr ⟨σ x, rfl⟩

/-- The adjacent transposition generator $s_i = (i, i + 1) \in \mathcal{I}_n$. -/
@[expose] def sGen (i : Fin (n - 1)) : SymmetricInverseMonoid n := ofPerm (transposition i)

lemma sGen_def (i : Fin (n - 1)) : sGen i = ofPerm (transposition i) := rfl

@[simp, grind =] lemma toPEquiv_sGen_apply (i : Fin (n - 1)) (x : Fin n) :
    (sGen i).toPEquiv x = some (transposition i x) := rfl

@[grind =] theorem mem_toPEquiv_sGen_iff {i : Fin (n - 1)} {x y : Fin n} :
    y ∈ (sGen i).toPEquiv x ↔ y = transposition i x := mem_toPEquiv_ofPerm_iff

@[simp, grind =] theorem sGen_mul_sGen (i : Fin (n - 1)) : sGen i * sGen i = 1 := by
  rw [sGen_def, ← ofPerm_mul, transposition_mul_self, ofPerm_one]

/-- The co-singleton partial identity $e_i = \mathrm{id}_{\{i\}^c} \in \mathcal{I}_n$. -/
@[expose] def eGen (i : Fin n) : SymmetricInverseMonoid n :=
  ⟨@PEquiv.ofSet (Fin n) ({i}ᶜ) (fun x ↦ inferInstanceAs (Decidable (x ≠ i)))⟩

lemma eGen_eq_partialId (i : Fin n) : eGen i = partialId ({i}ᶜ) := ext_mem_iff fun _ _ ↦ by
  simp [eGen, partialId_def]

@[grind =] theorem mem_toPEquiv_eGen_iff {i x y : Fin n} :
    y ∈ (eGen i).toPEquiv x ↔ x ≠ i ∧ x = y := by
  rw [eGen_eq_partialId, mem_toPEquiv_partialId_iff]; rfl

@[simp, grind =] theorem dom_eGen (i : Fin n) : (eGen i).dom = {i}ᶜ := by
  rw [eGen_eq_partialId, dom_partialId]

@[simp, grind =] theorem ran_eGen (i : Fin n) : (eGen i).ran = {i}ᶜ := by
  rw [eGen_eq_partialId, ran_partialId]

@[simp, grind =] theorem eGen_mul_eGen (i : Fin n) : eGen i * eGen i = eGen i := by
  rw [eGen_eq_partialId, partialId_mul_partialId, Set.inter_self]

/-- Co-singleton partial identities commute in $\mathcal{I}_n$. -/
theorem eGen_comm (i j : Fin n) : eGen i * eGen j = eGen j * eGen i := by
  rw [eGen_eq_partialId, eGen_eq_partialId, partialId_mul_partialId, Set.inter_comm,
    ← partialId_mul_partialId]

private lemma permOfDomUniv {α : SymmetricInverseMonoid n} (hdom : α.dom = Set.univ) :
    ∃ σ : Equiv.Perm (Fin n), α = ofPerm σ := by
  have htot : ∀ x : Fin n, (α.toPEquiv x).isSome := fun x ↦
    show x ∈ α.dom from hdom ▸ Set.mem_univ x
  let f : Fin n → Fin n := fun x ↦ (α.toPEquiv x).get (htot x)
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hx : f x ∈ α.toPEquiv x := Option.mem_def.mpr (Option.some_get _).symm
    exact α.toPEquiv.inj (hxy ▸ hx) (Option.mem_def.mpr (Option.some_get _).symm)
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  refine ⟨σ, ext_mem_iff fun x y ↦ ?_⟩
  rw [mem_toPEquiv_ofPerm_iff, Option.mem_def]; simp only [σ, Equiv.coe_ofBijective, f]
  exact ⟨fun hy ↦ (Option.some.inj ((Option.some_get (htot x)).trans hy)).symm,
    fun hy ↦ hy ▸ (Option.some_get (htot x)).symm⟩

/-- An element $\alpha \in \mathcal{I}_n$ is a unit iff $\mathrm{dom}(\alpha) = \mathrm{Fin}\,n$. -/
theorem isUnit_iff_dom_eq_univ {α : SymmetricInverseMonoid n} : IsUnit α ↔ α.dom = Set.univ := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hdom ↦ ?_⟩
  · have h1 : (α * (u⁻¹ : (SymmetricInverseMonoid n)ˣ)).dom = Set.univ := by
      rw [← hu, Units.mul_inv, dom_one]
    exact Set.eq_univ_of_univ_subset (h1 ▸ dom_mul_subset α _)
  · obtain ⟨σ, rfl⟩ := permOfDomUniv hdom
    exact ⟨⟨ofPerm σ, ofPerm σ⁻¹, by rw [← ofPerm_mul, inv_mul_cancel, ofPerm_one],
      by rw [← ofPerm_mul, mul_inv_cancel, ofPerm_one]⟩, rfl⟩

/-- An element $\alpha \in \mathcal{I}_n$ is a unit iff it comes from a permutation of `Fin n`. -/
theorem isUnit_iff_exists_ofPerm {α : SymmetricInverseMonoid n} :
    IsUnit α ↔ ∃ σ : Equiv.Perm (Fin n), α = ofPerm σ :=
  ⟨fun hu ↦ permOfDomUniv (isUnit_iff_dom_eq_univ.mp hu),
    fun ⟨σ, hσ⟩ ↦ isUnit_iff_dom_eq_univ.mpr (hσ ▸ dom_ofPerm σ)⟩

/-- At $n = 0$, $\mathcal{I}_0$ has a unique element (the empty partial bijection). -/
instance instUniqueZero : Unique (SymmetricInverseMonoid 0) :=
  ⟨⟨1⟩, fun _ ↦ ext_mem_iff fun x _ ↦ x.elim0⟩

/-- For $n \ge 1$, $\mathcal{I}_n$ is nontrivial ($1 \ne e_0$). -/
theorem nontrivial_of_one_le (hn : 1 ≤ n) : Nontrivial (SymmetricInverseMonoid n) := by
  refine ⟨⟨1, eGen ⟨0, hn⟩, fun h ↦ ?_⟩⟩
  have hd := congrArg dom h; rw [dom_one, dom_eGen] at hd
  exact (hd ▸ Set.mem_univ _ : (⟨0, hn⟩ : Fin n) ∈ ({(⟨0, hn⟩ : Fin n)}ᶜ : Set (Fin n))) rfl

/-- Typeclass nontriviality of $\mathcal{I}_n$ for nonzero $n$. -/
instance instNontrivial [NeZero n] : Nontrivial (SymmetricInverseMonoid n) :=
  nontrivial_of_one_le (Nat.pos_of_ne_zero (NeZero.ne n))

end Basic
end SymmetricInverseMonoid

/-! ### 2. Gilbert–East Presentation of $\mathcal{I}_n$ ($n \ge 0$) -/

/-- Generating alphabet $X_{\mathcal{I}_n} = \{s_0, \dots, s_{n-2}\} \sqcup \{e_0, \dots, e_{n-1}\}$
for the Gilbert–East presentation of $\mathcal{I}_n$. -/
abbrev SymmInvGen (n : ℕ) : Type := Fin (n - 1) ⊕ Fin n

/-- Evaluation of generators `SymmInvGen n` in `SymmetricInverseMonoid n`. -/
@[expose] def symmInvEval (n : ℕ) : SymmInvGen n → SymmetricInverseMonoid n :=
  Sum.elim SymmetricInverseMonoid.sGen SymmetricInverseMonoid.eGen

lemma symmInvEval_def (n : ℕ) :
    symmInvEval n = Sum.elim SymmetricInverseMonoid.sGen SymmetricInverseMonoid.eGen := rfl

@[simp, grind =] lemma symmInvEval_inl (n : ℕ) (i : Fin (n - 1)) :
    symmInvEval n (Sum.inl i) = SymmetricInverseMonoid.sGen i := rfl

@[simp, grind =] lemma symmInvEval_inr (n : ℕ) (i : Fin n) :
    symmInvEval n (Sum.inr i) = SymmetricInverseMonoid.eGen i := rfl

/-- Defining relations `(In1)`–`(In8)` for the Gilbert–East presentation of $\mathcal{I}_n$. -/
inductive SymmInvRel (n : ℕ) : FreeMonoid (SymmInvGen n) → FreeMonoid (SymmInvGen n) → Prop
  | in1 (i : Fin (n - 1)) : SymmInvRel n (.of (.inl i) * .of (.inl i)) 1
  | in2 {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      SymmInvRel n (.of (.inl i) * .of (.inl j)) (.of (.inl j) * .of (.inl i))
  | in3 {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      SymmInvRel n (.of (.inl i) * .of (.inl j) * .of (.inl i))
        (.of (.inl j) * .of (.inl i) * .of (.inl j))
  | in4 (i : Fin n) : SymmInvRel n (.of (.inr i) * .of (.inr i)) (.of (.inr i))
  | in5 (i j : Fin n) : SymmInvRel n (.of (.inr i) * .of (.inr j)) (.of (.inr j) * .of (.inr i))
  | in6 {i : Fin (n - 1)} {j : Fin n} (h1 : j ≠ strand i) (h2 : j ≠ strandSucc i) :
      SymmInvRel n (.of (.inl i) * .of (.inr j)) (.of (.inr j) * .of (.inl i))
  | in7 (i : Fin (n - 1)) : SymmInvRel n (.of (.inl i) * .of (.inr (strand i)))
      (.of (.inr (strandSucc i)) * .of (.inl i))
  | in8 (i : Fin (n - 1)) :
      SymmInvRel n (.of (.inr (strand i)) * .of (.inr (strandSucc i)) * .of (.inl i))
        (.of (.inr (strand i)) * .of (.inr (strandSucc i)))

/-- Defining relation predicate `symmInvRels n` on `FreeMonoid (SymmInvGen n)`. -/
@[expose] def symmInvRels (n : ℕ) :
    FreeMonoid (SymmInvGen n) → FreeMonoid (SymmInvGen n) → Prop := SymmInvRel n

lemma symmInvRels_def (n : ℕ) : symmInvRels n = SymmInvRel n := rfl

namespace SymmetricInverseMonoid
section GilbertEastPresentation
private lemma coxeterLiftable {n : ℕ} {M : Type*} [Monoid M] (f : Fin (n - 1) → M)
    (h1 : ∀ i, f i * f i = 1)
    (h2 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i → f i * f j = f j * f i)
    (h3 : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i →
      f i * f j * f i = f j * f i * f j) :
    CoxeterMatrix.IsLiftable (CoxeterMatrix.A (n - 1)) (fun i ↦ MulOpposite.op (f i)) :=
  fun i j ↦ by
    rcases eq_or_ne i j with rfl | hij
    · rw [CoxeterMatrix.diagonal, pow_one, ← MulOpposite.op_mul, h1, MulOpposite.op_one]
    · have hv : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      by_cases hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i
      · rw [coxeterMatrixA_eq_three hadj, ← MulOpposite.op_mul, ← MulOpposite.op_pow]
        refine congrArg MulOpposite.op ?_
        calc (f j * f i) ^ 3 = (f j * f i * f j) * (f i * f j * f i) := by
              simp only [pow_succ, pow_zero, one_mul, mul_assoc]
          _ = 1 := by rw [h3 hadj]; simp only [mul_assoc, ← mul_assoc (f j) (f j), h1, one_mul,
              ← mul_assoc (f i) (f i)]
      · have hfar : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i := by omega
        rw [coxeterMatrixA_eq_two hfar, ← MulOpposite.op_mul, ← MulOpposite.op_pow]
        refine congrArg MulOpposite.op ?_
        rw [pow_two, mul_assoc (f j) (f i), ← mul_assoc (f i) (f j), h2 hfar]
        simp only [← mul_assoc, h1, one_mul]

private lemma symmInvRels_sound (n : ℕ) (a b : FreeMonoid (SymmInvGen n)) (h : symmInvRels n a b) :
    FreeMonoid.lift (symmInvEval n) a = FreeMonoid.lift (symmInvEval n) b := by
  have hse {i : Fin (n - 1)} {j k : Fin n} (hjk : transposition i k = j) :
      sGen i * eGen j = eGen k * sGen i := ext_mem_iff fun x y ↦ by
    simp only [mem_toPEquiv_mul_iff, mem_toPEquiv_sGen_iff, mem_toPEquiv_eGen_iff]
    refine ⟨fun ⟨_, hzx, hz, hzy⟩ ↦ ⟨x, ⟨fun hxk ↦ hz (hzx.trans (hxk ▸ hjk)), rfl⟩,
        hzy.symm.trans hzx⟩,
      fun ⟨_, ⟨hxk, hxz⟩, hzy⟩ ↦ ⟨transposition i x, rfl, fun hzj ↦ hxk ?_, (hxz ▸ hzy).symm⟩⟩
    simpa only [← Equiv.Perm.mul_apply, transposition_mul_self, Equiv.Perm.one_apply] using
      congrArg (transposition i) (hzj.trans hjk.symm)
  cases h with
  | in1 i => simp [sGen_mul_sGen]
  | in2 h => simp [sGen_def, ← ofPerm_mul, transposition_mul_transposition_comm h]
  | in3 h =>
    simp only [map_mul, FreeMonoid.lift_eval_of, symmInvEval_inl, sGen_def, ← ofPerm_mul]
    rw [← mul_assoc (transposition _), transposition_braid h, mul_assoc]
  | in4 i => simp [eGen_mul_eGen]
  | in5 i j => simp [eGen_comm]
  | in6 h1 h2 => exact hse (by rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2])
  | in7 i => exact hse (transposition_apply_strandSucc i)
  | in8 i =>
    refine ext_mem_iff fun x y ↦ ?_
    simp only [map_mul, FreeMonoid.lift_eval_of, symmInvEval_inl, symmInvEval_inr,
      mem_toPEquiv_mul_iff, mem_toPEquiv_eGen_iff, mem_toPEquiv_sGen_iff]
    refine ⟨fun ⟨_, ⟨_, ⟨hx1, hxw⟩, hx2, hwz⟩, hzy⟩ ↦ ⟨x, ⟨hx1, rfl⟩, hxw ▸ hx2, ?_⟩,
      fun ⟨_, ⟨hx1, hxw⟩, hx2, hxy⟩ ↦ ⟨x, ⟨x, ⟨hx1, rfl⟩, hxw ▸ hx2, rfl⟩, ?_⟩⟩
    · rw [hzy, transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne (hwz ▸ hxw ▸ hx1) (hwz ▸ hx2), ← hwz, ← hxw]
    · rw [← hxy, ← hxw, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hx1 (hxw ▸ hx2)]

private noncomputable def evalHom (n : ℕ) :
    PresentedMonoid (symmInvRels n) →* SymmetricInverseMonoid n :=
  PresentedMonoid.lift (symmInvEval n) (symmInvRels_sound n)

private def sBar {n : ℕ} (i : Fin (n - 1)) : PresentedMonoid (symmInvRels n) := .of _ (Sum.inl i)

private def eBar {n : ℕ} (i : Fin n) : PresentedMonoid (symmInvRels n) := .of _ (Sum.inr i)

private lemma sBar_mul_sBar {n : ℕ} (i : Fin (n - 1)) : sBar i * sBar i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.in1 i)

private lemma sBar_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sBar i * sBar j = sBar j * sBar i := PresentedMonoid.mk_eq_mk_of_rel (.in2 h)

private lemma sBar_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sBar i * sBar j * sBar i = sBar j * sBar i * sBar j := PresentedMonoid.mk_eq_mk_of_rel (.in3 h)

private lemma eBar_mul_eBar {n : ℕ} (i : Fin n) : eBar i * eBar i = eBar i :=
  PresentedMonoid.mk_eq_mk_of_rel (.in4 i)

private lemma eBar_comm {n : ℕ} (i j : Fin n) : eBar i * eBar j = eBar j * eBar i :=
  PresentedMonoid.mk_eq_mk_of_rel (.in5 i j)

private lemma sBar_mul_eBar_of_ne {n : ℕ} {i : Fin (n - 1)} {j : Fin n}
    (h1 : j ≠ strand i) (h2 : j ≠ strandSucc i) : sBar i * eBar j = eBar j * sBar i :=
  PresentedMonoid.mk_eq_mk_of_rel (.in6 h1 h2)

private lemma sBar_mul_eBar_strand {n : ℕ} (i : Fin (n - 1)) :
    sBar i * eBar (strand i) = eBar (strandSucc i) * sBar i :=
  PresentedMonoid.mk_eq_mk_of_rel (.in7 i)

private lemma sBar_mul_eBar_strandSucc {n : ℕ} (i : Fin (n - 1)) :
    sBar i * eBar (strandSucc i) = eBar (strand i) * sBar i := by
  rw [← mul_one (sBar i * eBar (strandSucc i)), ← sBar_mul_sBar i, ← mul_assoc (sBar i * eBar _),
    mul_assoc (sBar i) (eBar _) (sBar i), ← sBar_mul_eBar_strand, ← mul_assoc (sBar i),
    sBar_mul_sBar, one_mul]

private lemma eBar_strand_mul_eBar_strandSucc_mul_sBar {n : ℕ} (i : Fin (n - 1)) :
    eBar (strand i) * eBar (strandSucc i) * sBar i = eBar (strand i) * eBar (strandSucc i) :=
  PresentedMonoid.mk_eq_mk_of_rel (.in8 i)

private lemma sBar_mul_eBar {n : ℕ} (i : Fin (n - 1)) (j : Fin n) :
    sBar i * eBar j = eBar (transposition i j) * sBar i := by
  by_cases h1 : j = strand i; · subst h1; rw [transposition_apply_strand, sBar_mul_eBar_strand]
  by_cases h2 : j = strandSucc i
  · subst h2; rw [transposition_apply_strandSucc, sBar_mul_eBar_strandSucc]
  · rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne h1 h2, sBar_mul_eBar_of_ne h1 h2]

private noncomputable def permLift {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    PresentedMonoid (symmInvRels n) :=
  MulOpposite.unop ((permCoxeterSystem n).lift ⟨fun i ↦ MulOpposite.op (sBar i),
    coxeterLiftable sBar sBar_mul_sBar sBar_comm sBar_braid⟩ σ)

private lemma permLift_one {n : ℕ} : permLift (1 : Equiv.Perm (Fin n)) = 1 := by simp [permLift]

private lemma permLift_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permLift (σ * τ) = permLift τ * permLift σ := by simp [permLift]

private lemma permLift_transposition {n : ℕ} (i : Fin (n - 1)) :
    permLift (transposition i) = sBar i := by simp [permLift, ← permCoxeterSystem_simple]

private lemma evalHom_permLift {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    evalHom n (permLift σ) = ofPerm σ := by
  obtain ⟨ω, rfl⟩ := (permCoxeterSystem n).wordProd_surjective σ
  rw [permCoxeterSystem_wordProd]; induction ω with
  | nil => simp [permLift_one]
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, permLift_mul, map_mul, permLift_transposition, ih,
      ofPerm_mul]; rfl

private lemma permLift_mul_eBar {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permLift σ * eBar j = eBar (σ⁻¹ j) * permLift σ := by
  obtain ⟨ω, rfl⟩ := (permCoxeterSystem n).wordProd_surjective σ
  rw [permCoxeterSystem_wordProd]; induction ω generalizing j with
  | nil => simp [permLift_one]
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, permLift_mul, permLift_transposition, mul_assoc,
      sBar_mul_eBar, ← mul_assoc, ih, mul_inv_rev, Equiv.Perm.mul_apply,
      show (transposition i)⁻¹ = transposition i from
        inv_eq_of_mul_eq_one_right (transposition_mul_self i), mul_assoc]

private noncomputable def eProd {n : ℕ} (S : Finset (Fin n)) : PresentedMonoid (symmInvRels n) :=
  (S.toList.map eBar).prod

private lemma eProd_empty {n : ℕ} : eProd (∅ : Finset (Fin n)) = 1 := by simp [eProd]

private lemma listEBar_comm {n : ℕ} (l : List (Fin n)) (j : Fin n) :
    (l.map eBar).prod * eBar j = eBar j * (l.map eBar).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc (eBar a),
      eBar_comm a j]

private lemma listEBar_perm {n : ℕ} {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) :
    (l₁.map (eBar (n := n))).prod = (l₂.map eBar).prod := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b l => simp only [List.map_cons, List.prod_cons, ← mul_assoc, eBar_comm b a]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

private lemma eProd_mul_eBar {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    eProd S * eBar j = eProd (insert j S) := by
  by_cases hj : j ∈ S
  · rw [Finset.insert_eq_of_mem hj]
    have hl : ∀ l : List (Fin n), j ∈ l → (l.map eBar).prod * eBar j = (l.map eBar).prod := by
      intro l hjl; induction l with
      | nil => cases hjl
      | cons a l ih =>
        rw [List.map_cons, List.prod_cons, mul_assoc]
        rcases List.mem_cons.mp hjl with rfl | hmem
        · rw [listEBar_comm, ← mul_assoc, eBar_mul_eBar]
        · rw [ih hmem]
    exact hl S.toList (Finset.mem_toList.mpr hj)
  · rw [eProd, eProd, listEBar_perm (Finset.toList_insert hj), List.map_cons, List.prod_cons,
      listEBar_comm]

private lemma eProd_mul_eBar_of_mem {n : ℕ} {S : Finset (Fin n)} {a : Fin n} (ha : a ∈ S) :
    eProd S * eBar a = eProd S := by rw [eProd_mul_eBar, Finset.insert_eq_of_mem ha]

private lemma evalHom_eProd {n : ℕ} (S : Finset (Fin n)) :
    evalHom n (eProd S) = partialId ((S : Set (Fin n))ᶜ) := by
  have hl : ∀ l : List (Fin n), evalHom n (l.map eBar).prod = partialId {x | x ∉ l} := fun l ↦ by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih, show evalHom n (eBar a) = eGen a from rfl,
        eGen_eq_partialId, partialId_mul_partialId]; congr 1; ext x; simp [not_or]
  rw [eProd, hl]; congr 1; ext x; simp

private lemma exists_eProd_mul_permLift {n : ℕ} (q : PresentedMonoid (symmInvRels n)) :
    ∃ (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)), q = eProd S * permLift σ := by
  induction q using PresentedMonoid.inductionOn with | h w =>
  suffices h : ∀ (y : FreeMonoid (SymmInvGen n)) (S : Finset (Fin n)) (σ : Equiv.Perm (Fin n)),
      ∃ (S' : Finset (Fin n)) (σ' : Equiv.Perm (Fin n)),
        eProd S * permLift σ * PresentedMonoid.mk (symmInvRels n) y = eProd S' * permLift σ' by
    simpa only [eProd_empty, permLift_one, one_mul] using h w ∅ 1
  intro y; induction y with
  | one => intro S σ; exact ⟨S, σ, by rw [map_one, mul_one]⟩
  | of g =>
    intro S σ; rcases g with i | j
    · refine ⟨S, transposition i * σ, ?_⟩; rw [permLift_mul, permLift_transposition, mul_assoc]; rfl
    · refine ⟨insert (σ⁻¹ j) S, σ, ?_⟩
      change eProd S * permLift σ * eBar j = eProd (insert (σ⁻¹ j) S) * permLift σ
      rw [mul_assoc, permLift_mul_eBar, ← mul_assoc, eProd_mul_eBar]
  | mul u v ihu ihv =>
    intro S σ; obtain ⟨S₁, σ₁, h₁⟩ := ihu S σ; rw [map_mul, ← mul_assoc, h₁]; exact ihv S₁ σ₁

private lemma exists_conj_strand {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∃ (hk : 0 < n - 1) (σ : Equiv.Perm (Fin n)), σ (strand ⟨0, hk⟩) = a ∧
      σ (strandSucc ⟨0, hk⟩) = b ∧ Equiv.swap a b = σ * transposition ⟨0, hk⟩ * σ⁻¹ := by
  have hk : 0 < n - 1 := by omega
  let i₀ : Fin (n - 1) := ⟨0, hk⟩
  have h01 : strand i₀ ≠ strandSucc i₀ := fun h ↦ by have := congrArg Fin.val h; simp [i₀] at this
  have hex : ∃ σ : Equiv.Perm (Fin n), σ (strand i₀) = a ∧ σ (strandSucc i₀) = b := by
    by_cases ha1 : a = strandSucc i₀
    · subst ha1; refine ⟨Equiv.swap (strand i₀) b * Equiv.swap (strand i₀) (strandSucc i₀), ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h01.symm hab]
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
    · let σ₁ := Equiv.swap (strand i₀) a
      have hne : σ₁ (strandSucc i₀) ≠ a := fun h ↦
        h01 (σ₁.injective ((Equiv.swap_apply_left (strand i₀) a).trans h.symm))
      refine ⟨Equiv.swap (σ₁ (strandSucc i₀)) b * σ₁, ?_, by simp [σ₁]⟩
      rw [Equiv.Perm.mul_apply, show σ₁ (strand i₀) = a from Equiv.swap_apply_left _ _,
        Equiv.swap_apply_of_ne_of_ne hne.symm hab]
  obtain ⟨σ, ha, hb⟩ := hex; refine ⟨hk, σ, ha, hb, ?_⟩
  rw [transposition_eq_swap]; refine Equiv.ext fun x ↦ ?_
  change (Equiv.swap a b) x = σ ((Equiv.swap (strand i₀) (strandSucc i₀)) (σ.symm x))
  by_cases hxa : x = a
  · rw [hxa, Equiv.swap_apply_left, ← ha, σ.symm_apply_apply, Equiv.swap_apply_left, hb]
  · by_cases hxb : x = b
    · rw [hxb, Equiv.swap_apply_right, ← hb, σ.symm_apply_apply, Equiv.swap_apply_right, ha]
    · have h1 : σ.symm x ≠ strand i₀ := fun h ↦ hxa (by rw [← ha, ← h, σ.apply_symm_apply])
      have h2 : σ.symm x ≠ strandSucc i₀ := fun h ↦ hxb (by rw [← hb, ← h, σ.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, Equiv.swap_apply_of_ne_of_ne h1 h2,
        σ.apply_symm_apply]

private lemma conj_pair {M : Type*} [Monoid M] {u v a b x y : M} (huv : u * v = 1)
    (ha : u * x = a * u) (hb : u * y = b * u) : a * b = u * (x * y) * v := by
  calc a * b = (a * (b * u)) * v := by simp only [mul_assoc, huv, mul_one]
    _ = u * (x * y) * v := by rw [← hb, ← mul_assoc a, ← ha]; simp only [mul_assoc]

private lemma conj_absorb {M : Type*} [Monoid M] {u v a b w x y z : M} (huv : u * v = 1)
    (hvu : v * u = 1) (ha : u * x = a * u) (hb : u * y = b * u) (hw : w = u * z * v)
    (hxyz : x * y * z = x * y) : a * b * w = a * b := by
  calc a * b * w = u * (x * y) * (v * u) * z * v := by
        rw [conj_pair huv ha hb, hw]; simp only [mul_assoc]
    _ = u * (x * y * z) * v := by rw [hvu, mul_one]; simp only [mul_assoc]
    _ = a * b := by rw [hxyz, ← conj_pair huv ha hb]

private lemma eProd_pair_mul_swap {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    eBar a * eBar b * permLift (Equiv.swap a b) = eBar a * eBar b := by
  obtain ⟨hk, σ, hσa, hσb, hconj⟩ := exists_conj_strand hab
  exact conj_absorb (by rw [← permLift_mul, mul_inv_cancel σ, permLift_one])
    (by rw [← permLift_mul, inv_mul_cancel σ, permLift_one])
    (by rw [permLift_mul_eBar, inv_inv, hσa]) (by rw [permLift_mul_eBar, inv_inv, hσb])
    (by rw [hconj, permLift_mul, permLift_mul, permLift_transposition, ← mul_assoc])
    (eBar_strand_mul_eBar_strandSucc_mul_sBar ⟨0, hk⟩)

private lemma perm_induction_on_support {n : ℕ} {P : Equiv.Perm (Fin n) → Prop} (h1 : P 1)
    (hstep : ∀ {a b : Fin n} {τ : Equiv.Perm (Fin n)}, a ≠ b →
      a ∈ (Equiv.swap a b * τ).supportFinset →
      b ∈ (Equiv.swap a b * τ).supportFinset →
        τ.supportFinset ⊆ (Equiv.swap a b * τ).supportFinset →
      P τ → P (Equiv.swap a b * τ)) (σ : Equiv.Perm (Fin n)) : P σ := by
  suffices h : ∀ (m : ℕ) (σ : Equiv.Perm (Fin n)), σ.supportFinset.card = m → P σ from
    h σ.supportFinset.card σ rfl
  intro m; induction m using Nat.strong_induction_on with | ind m ih =>
  intro σ hm; by_cases hs1 : σ = 1; · exact hs1 ▸ h1
  obtain ⟨a, ha⟩ :=
    Finset.ne_empty_iff_nonempty.mp (Equiv.Perm.supportFinset_eq_empty_iff.not.mpr hs1)
  let b : Fin n := σ a; have hab : a ≠ b := (Equiv.Perm.mem_supportFinset_iff.mp ha).symm
  have hb : b ∈ σ.supportFinset :=
    Equiv.Perm.mem_supportFinset_iff.mpr fun hbb ↦ hab (σ.injective hbb).symm
  let τ : Equiv.Perm (Fin n) := Equiv.swap a b * σ
  have hσ : σ = Equiv.swap a b * τ := by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hsub : τ.supportFinset ⊆ σ.supportFinset.erase a := fun x hx ↦ by
    rw [Equiv.Perm.mem_supportFinset_iff] at hx; rw [Finset.mem_erase,
        Equiv.Perm.mem_supportFinset_iff]
    refine ⟨fun hxa ↦ hx (by simp [τ, hxa, b]), fun htx ↦ hx ?_⟩
    have hxa : x ≠ a := fun h ↦ (h ▸ Equiv.Perm.mem_supportFinset_iff.mp ha) htx
    have hxb : x ≠ b := fun h ↦ hab ((σ.injective (htx.trans h)).symm.trans h)
    simp [τ, htx, Equiv.swap_apply_of_ne_of_ne hxa hxb]
  have hlt := hm ▸ (Finset.card_le_card hsub).trans_lt (Finset.card_erase_lt_of_mem ha)
  have hsub' : τ.supportFinset ⊆ (Equiv.swap a b * τ).supportFinset :=
    hσ ▸ hsub.trans (Finset.erase_subset a σ.supportFinset)
  rw [hσ]; exact hstep hab (hσ ▸ ha) (hσ ▸ hb) hsub' (ih _ hlt τ rfl)

private lemma eProd_mul_permLift_of_support_subset {n : ℕ} {S : Finset (Fin n)}
    {τ : Equiv.Perm (Fin n)} (hτ : τ.supportFinset ⊆ S) : eProd S * permLift τ = eProd S := by
  refine perm_induction_on_support (P :=
    fun σ ↦ σ.supportFinset ⊆ S → eProd S * permLift σ = eProd S)
    (fun _ ↦ by rw [permLift_one, mul_one]) (fun {a b σ'} hab ha hb hsub' ih hsub ↦ ?_) τ hτ
  calc eProd S * permLift (Equiv.swap a b * σ')
      = eProd S * permLift (Equiv.swap a b) := by
        rw [permLift_mul, ← mul_assoc, ih (hsub'.trans hsub)]
    _ = eProd S * (eBar a * eBar b * permLift (Equiv.swap a b)) := by
        rw [← mul_assoc (eProd S) (eBar a * eBar b), ← mul_assoc (eProd S) (eBar a),
          eProd_mul_eBar_of_mem (hsub ha), eProd_mul_eBar_of_mem (hsub hb)]
    _ = eProd S := by
        rw [eProd_pair_mul_swap hab, ← mul_assoc, eProd_mul_eBar_of_mem (hsub ha),
          eProd_mul_eBar_of_mem (hsub hb)]

private lemma evalHom_injective (n : ℕ) : Function.Injective (evalHom n) := fun q₁ q₂ hq ↦ by
  obtain ⟨S₁, σ₁, rfl⟩ := exists_eProd_mul_permLift q₁
  obtain ⟨S₂, σ₂, rfl⟩ := exists_eProd_mul_permLift q₂
  have hd : ∀ (S : Finset (Fin n)) σ, (evalHom n (eProd S * permLift σ)).dom = (S : Set _)ᶜ := by
    intro S σ; rw [map_mul, evalHom_eProd, evalHom_permLift]; ext x
    simp only [mem_dom_iff, mem_toPEquiv_mul_iff, mem_toPEquiv_partialId_iff,
      mem_toPEquiv_ofPerm_iff]
    exact ⟨by rintro ⟨_, _, ⟨hz, _⟩, _⟩; exact hz, fun hx ↦ ⟨σ x, x, ⟨hx, rfl⟩, rfl⟩⟩
  obtain rfl : S₁ = S₂ :=
    Finset.coe_injective (compl_injective ((hd S₁ σ₁).symm.trans (hq ▸ hd S₂ σ₂)))
  let τ : Equiv.Perm (Fin n) := σ₂⁻¹ * σ₁
  have hσ₁ : σ₁ = σ₂ * τ := by rw [← mul_assoc, mul_inv_cancel, one_mul]
  have hsupp : τ.supportFinset ⊆ S₁ := fun x hx ↦ by
    by_contra hxS; rw [Equiv.Perm.mem_supportFinset_iff] at hx
    have hval := congrArg (fun γ : SymmetricInverseMonoid n ↦ γ.toPEquiv x) hq
    simp only [map_mul, evalHom_eProd, evalHom_permLift] at hval
    have hm1 : σ₁ x ∈ (partialId ((S₁ : Set (Fin n))ᶜ) * ofPerm σ₁).toPEquiv x :=
      mem_toPEquiv_mul_iff.mpr ⟨x, mem_toPEquiv_partialId_iff.mpr ⟨hxS, rfl⟩,
        mem_toPEquiv_ofPerm_iff.mpr rfl⟩
    rw [hval] at hm1; rcases mem_toPEquiv_mul_iff.mp hm1 with ⟨z, hz1, hz2⟩
    exact hx (by simp [τ, ← (mem_toPEquiv_partialId_iff.mp hz1).2, mem_toPEquiv_ofPerm_iff.mp hz2])
  rw [hσ₁, permLift_mul, ← mul_assoc, eProd_mul_permLift_of_support_subset hsupp]

private lemma evalHom_surjective (n : ℕ) : Function.Surjective (evalHom n) := fun α ↦ by
  classical
  have hbij : {x : Fin n // x ∈ α.dom} ≃ {y : Fin n // y ∈ α.ran} :=
    Equiv.ofBijective (fun x ↦ ⟨(α.toPEquiv x.val).get x.property,
        mem_ran_iff.mpr ⟨x.val, Option.mem_def.mpr (Option.some_get x.property).symm⟩⟩)
      ⟨fun x y hxy ↦ Subtype.ext <| by
        have hv : (α.toPEquiv x.val).get x.property = (α.toPEquiv y.val).get y.property :=
          congrArg Subtype.val hxy
        exact α.toPEquiv.inj (hv ▸ Option.mem_def.mpr (Option.some_get x.property).symm)
          (Option.mem_def.mpr (Option.some_get y.property).symm), fun ⟨y, hy⟩ ↦
        let ⟨x, hx⟩ := mem_ran_iff.mp hy
        ⟨⟨x, mem_dom_iff.mpr ⟨y, hx⟩⟩,
          Subtype.ext (Option.some.inj ((Option.some_get _).trans hx))⟩⟩
  have hcardCompl : Fintype.card {x : Fin n // x ∉ α.dom} =
      Fintype.card {y : Fin n // y ∉ α.ran} := by
    have := Fintype.card_congr hbij; have := Fintype.card_subtype_compl (fun x ↦ x ∈ α.dom)
    have := Fintype.card_subtype_compl (fun y ↦ y ∈ α.ran); omega
  let eCompl := Fintype.equivOfCardEq hcardCompl
  let f : Fin n → Fin n := fun x ↦
    if hx : x ∈ α.dom then (α.toPEquiv x).get hx else (eCompl ⟨x, hx⟩).val
  have hinj : Function.Injective f := fun x y hxy ↦ by
    by_cases hx : x ∈ α.dom <;> by_cases hy : y ∈ α.dom <;>
      simp only [f, hx, hy, ↓reduceDIte] at hxy
    · exact α.toPEquiv.inj (hxy ▸ Option.mem_def.mpr (Option.some_get hx).symm)
        (Option.mem_def.mpr (Option.some_get hy).symm)
    · exact absurd (mem_ran_iff.mpr ⟨x, hxy ▸ Option.mem_def.mpr (Option.some_get hx).symm⟩)
        (eCompl ⟨y, hy⟩).property
    · exact absurd (mem_ran_iff.mpr ⟨y, hxy.symm ▸ Option.mem_def.mpr (Option.some_get hy).symm⟩)
        (eCompl ⟨x, hx⟩).property
    · exact congrArg Subtype.val (eCompl.injective (Subtype.ext hxy))
  let σ := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  let S : Finset (Fin n) := Finset.univ.filter (· ∉ α.dom)
  have hσ (x : Fin n) (hx : x ∈ α.dom) : σ x = (α.toPEquiv x).get hx := by
    simp only [σ, Equiv.coe_ofBijective, f, hx, ↓reduceDIte]
  refine ⟨eProd S * permLift σ, ext_mem_iff fun x y ↦ ?_⟩
  rw [map_mul, evalHom_eProd, evalHom_permLift]
  simp only [mem_toPEquiv_mul_iff, mem_toPEquiv_partialId_iff, Set.mem_compl_iff, Finset.mem_coe,
    mem_toPEquiv_ofPerm_iff]
  refine ⟨by rintro ⟨_, ⟨hz, rfl⟩, rfl⟩; have hz' : x ∈ α.dom := by simpa [S] using hz
             rw [hσ x hz']; exact Option.mem_def.mpr (Option.some_get hz').symm, fun hy ↦ ?_⟩
  have hx : x ∈ α.dom := mem_dom_iff.mpr ⟨y, hy⟩
  exact ⟨x, ⟨by simpa [S] using hx, rfl⟩,
    (hσ x hx).symm ▸ (Option.some.inj ((Option.some_get hx).trans hy)).symm⟩

/-- Canonical monoid isomorphism between `PresentedMonoid (symmInvRels n)` and $\mathcal{I}_n$. -/
noncomputable def presentedMulEquiv (n : ℕ) :
    PresentedMonoid (symmInvRels n) ≃* SymmetricInverseMonoid n :=
  MulEquiv.ofBijective (evalHom n) ⟨evalHom_injective n, evalHom_surjective n⟩

@[simp, grind =] lemma presentedMulEquiv_of (n : ℕ) (g : SymmInvGen n) :
    presentedMulEquiv n (PresentedMonoid.of (symmInvRels n) g) = symmInvEval n g := by
  simp [presentedMulEquiv, evalHom]

@[simp, grind =] lemma presentedMulEquiv_apply (n : ℕ) (w : FreeMonoid (SymmInvGen n)) :
    presentedMulEquiv n (PresentedMonoid.mk (symmInvRels n) w) =
      FreeMonoid.lift (symmInvEval n) w := by
  induction w with
  | one => simp
  | of g => rw [FreeMonoid.lift_eval_of]; exact presentedMulEquiv_of n g
  | mul u v ihu ihv => simp only [map_mul, ihu, ihv]

/-- Surjectivity of `FreeMonoid.lift (symmInvEval n)` onto $\mathcal{I}_n$ for all $n \ge 0$. -/
theorem surjective_lift_symmInvEval (n : ℕ) :
    Function.Surjective (FreeMonoid.lift (symmInvEval n)) := fun α ↦ by
  rcases evalHom_surjective n α with ⟨q, rfl⟩
  rcases PresentedMonoid.surjective_mk q with ⟨w, rfl⟩; exact ⟨w, rfl⟩

/-- Kernel characterization of the Gilbert–East presentation of $\mathcal{I}_n$ ($n \ge 0$). -/
theorem lift_symmInvEval_eq_iff (n : ℕ) (u v : FreeMonoid (SymmInvGen n)) :
    FreeMonoid.lift (symmInvEval n) u = FreeMonoid.lift (symmInvEval n) v ↔
      conGen (symmInvRels n) u v := by
  rw [← PresentedMonoid.mk_eq_mk_iff]
  exact ⟨fun h ↦ (presentedMulEquiv n).injective h, congrArg (evalHom n)⟩

end GilbertEastPresentation
end SymmetricInverseMonoid

/-! ### 3. Popova's Minimal-Generator Presentation of $\mathcal{I}_n$ ($n \ge 1$) -/

/-- Generating alphabet $X_{\mathcal{I}_n}' = \{s_0, \dots, s_{n-2}\} \sqcup \{e\}$ for Popova's
presentation of $\mathcal{I}_n$ ($n \ge 1$). -/
abbrev PopovaGen (n : ℕ) : Type := Fin (n - 1) ⊕ Unit

/-- Evaluation of Popova's generators `PopovaGen n` in `SymmetricInverseMonoid n` ($n \ge 1$). -/
@[expose] def popovaEval (n : ℕ) (hn : 1 ≤ n) : PopovaGen n → SymmetricInverseMonoid n :=
  Sum.elim SymmetricInverseMonoid.sGen (fun _ ↦ SymmetricInverseMonoid.eGen ⟨0, hn⟩)

lemma popovaEval_def (n : ℕ) (hn : 1 ≤ n) :
    popovaEval n hn =
      Sum.elim SymmetricInverseMonoid.sGen (fun _ ↦ SymmetricInverseMonoid.eGen ⟨0, hn⟩) := rfl

@[simp, grind =] lemma popovaEval_inl (n : ℕ) (hn : 1 ≤ n) (i : Fin (n - 1)) :
    popovaEval n hn (Sum.inl i) = SymmetricInverseMonoid.sGen i := rfl

@[simp, grind =] lemma popovaEval_inr (n : ℕ) (hn : 1 ≤ n) :
    popovaEval n hn (Sum.inr ()) = SymmetricInverseMonoid.eGen ⟨0, hn⟩ := rfl

/-- Defining relations `(In1)`–`(In3)` and `(In9)`–`(In11)` for Popova's presentation of
$\mathcal{I}_n$. -/
inductive PopovaRel (n : ℕ) : FreeMonoid (PopovaGen n) → FreeMonoid (PopovaGen n) → Prop
  | in1 (i : Fin (n - 1)) : PopovaRel n (.of (.inl i) * .of (.inl i)) 1
  | in2 {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
      PopovaRel n (.of (.inl i) * .of (.inl j)) (.of (.inl j) * .of (.inl i))
  | in3 {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
      PopovaRel n (.of (.inl i) * .of (.inl j) * .of (.inl i))
        (.of (.inl j) * .of (.inl i) * .of (.inl j))
  | in9 : PopovaRel n (.of (.inr ()) * .of (.inr ())) (.of (.inr ()))
  | in10a (h : 0 < n - 1) : PopovaRel n
      (.of (.inr ()) * .of (.inl ⟨0, h⟩) * .of (.inr ()) * .of (.inl ⟨0, h⟩))
      (.of (.inr ()) * .of (.inl ⟨0, h⟩) * .of (.inr ()))
  | in10b (h : 0 < n - 1) : PopovaRel n
      (.of (.inr ()) * .of (.inl ⟨0, h⟩) * .of (.inr ()))
      (.of (.inl ⟨0, h⟩) * .of (.inr ()) * .of (.inl ⟨0, h⟩) * .of (.inr ()))
  | in11 {i : Fin (n - 1)} (hi : 1 ≤ (i : ℕ)) :
      PopovaRel n (.of (.inr ()) * .of (.inl i)) (.of (.inl i) * .of (.inr ()))

/-- Defining relation predicate `popovaRels n` on `FreeMonoid (PopovaGen n)` for $\mathcal{I}_n$. -/
@[expose] def popovaRels (n : ℕ) : FreeMonoid (PopovaGen n) → FreeMonoid (PopovaGen n) → Prop :=
  PopovaRel n

lemma popovaRels_def (n : ℕ) : popovaRels n = PopovaRel n := rfl

namespace SymmetricInverseMonoid
section PopovaPresentation

private def popovaToSymmInvGen (n : ℕ) (hn : 1 ≤ n) :
    PopovaGen n → PresentedMonoid (symmInvRels n) := Sum.elim sBar (fun _ ↦ eBar ⟨0, hn⟩)

private lemma popovaToSymmInv_rel {n : ℕ} (hn : 1 ≤ n) {a b : FreeMonoid (PopovaGen n)}
    (h : popovaRels n a b) :
    FreeMonoid.lift (popovaToSymmInvGen n hn) a = FreeMonoid.lift (popovaToSymmInvGen n hn) b := by
  have he (h0 : 0 < n - 1) : eBar (strand (⟨0, h0⟩ : Fin (n - 1))) * sBar ⟨0, h0⟩ *
      eBar (strand ⟨0, h0⟩) = eBar (strand ⟨0, h0⟩) * eBar (strandSucc ⟨0, h0⟩) := by
    rw [mul_assoc, sBar_mul_eBar_strand, ← mul_assoc, eBar_strand_mul_eBar_strandSucc_mul_sBar]
  cases h with
  | in1 i => simp [popovaToSymmInvGen, sBar_mul_sBar]
  | in2 h => exact sBar_comm h
  | in3 h => exact sBar_braid h
  | in9 => exact eBar_mul_eBar _
  | in10a h =>
    have h0 : (⟨0, hn⟩ : Fin n) = strand ⟨0, h⟩ := Fin.ext (by simp)
    simp only [map_mul, FreeMonoid.lift_eval_of, popovaToSymmInvGen, Sum.elim_inr, Sum.elim_inl]
    rw [h0, he h, eBar_strand_mul_eBar_strandSucc_mul_sBar]
  | in10b h =>
    let i₀ : Fin (n - 1) := ⟨0, h⟩
    have h0 : (⟨0, hn⟩ : Fin n) = strand i₀ := Fin.ext (by simp [i₀])
    have h2 : sBar i₀ * (eBar (strand i₀) * sBar i₀ * eBar (strand i₀)) =
        eBar (strand i₀) * eBar (strandSucc i₀) := by
      rw [he h, ← mul_assoc, sBar_mul_eBar_strand, mul_assoc, sBar_mul_eBar_strandSucc,
        ← mul_assoc (eBar _), eBar_comm, eBar_strand_mul_eBar_strandSucc_mul_sBar]
    simp only [map_mul, FreeMonoid.lift_eval_of, popovaToSymmInvGen, Sum.elim_inr, Sum.elim_inl]
    rw [h0, mul_assoc (sBar i₀) (eBar (strand i₀)), mul_assoc (sBar i₀), h2, he h]
  | @in11 i hi =>
    exact (sBar_mul_eBar_of_ne (fun h ↦ by have := congrArg Fin.val h; simp at this; omega)
      (fun h ↦ by have := congrArg Fin.val h; simp at this)).symm

private noncomputable def popovaToSymmInv (n : ℕ) (hn : 1 ≤ n) :
    PresentedMonoid (popovaRels n) →* PresentedMonoid (symmInvRels n) :=
  PresentedMonoid.lift (popovaToSymmInvGen n hn) (fun _ _ h ↦ popovaToSymmInv_rel hn h)

private def sP {n : ℕ} (i : Fin (n - 1)) : PresentedMonoid (popovaRels n) := .of _ (Sum.inl i)

private def eP {n : ℕ} : PresentedMonoid (popovaRels n) := .of _ (Sum.inr ())

private lemma sP_mul_sP {n : ℕ} (i : Fin (n - 1)) : sP i * sP i = 1 :=
  PresentedMonoid.mk_eq_mk_of_rel (.in1 i)

private lemma sP_comm {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sP i * sP j = sP j * sP i := PresentedMonoid.mk_eq_mk_of_rel (.in2 h)

private lemma sP_braid {n : ℕ} {i j : Fin (n - 1)} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sP i * sP j * sP i = sP j * sP i * sP j := PresentedMonoid.mk_eq_mk_of_rel (.in3 h)

private lemma eP_mul_eP {n : ℕ} : (eP (n := n)) * eP = eP := PresentedMonoid.mk_eq_mk_of_rel .in9

private lemma eP_in10a {n : ℕ} (hk : 0 < n - 1) :
    eP * sP ⟨0, hk⟩ * eP * sP ⟨0, hk⟩ = eP * sP ⟨0, hk⟩ * eP :=
  PresentedMonoid.mk_eq_mk_of_rel (.in10a hk)

private lemma eP_in10b {n : ℕ} (hk : 0 < n - 1) :
    eP * sP ⟨0, hk⟩ * eP = sP ⟨0, hk⟩ * eP * sP ⟨0, hk⟩ * eP :=
  PresentedMonoid.mk_eq_mk_of_rel (.in10b hk)

private lemma eP_comm_sP {n : ℕ} {i : Fin (n - 1)} (hi : 1 ≤ (i : ℕ)) :
    eP * sP i = sP i * eP := PresentedMonoid.mk_eq_mk_of_rel (.in11 hi)

private noncomputable def permP {n : ℕ} (σ : Equiv.Perm (Fin n)) : PresentedMonoid (popovaRels n) :=
  MulOpposite.unop ((permCoxeterSystem n).lift ⟨fun i ↦ MulOpposite.op (sP i),
    coxeterLiftable sP sP_mul_sP sP_comm sP_braid⟩ σ)

private lemma permP_one {n : ℕ} : permP (1 : Equiv.Perm (Fin n)) = 1 := by simp [permP]

private lemma permP_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permP (σ * τ) = permP τ * permP σ := by simp [permP]

private lemma permP_transposition {n : ℕ} (i : Fin (n - 1)) : permP (transposition i) = sP i := by
  simp [permP, ← permCoxeterSystem_simple]

private lemma permP_comm_eP {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)}
    (hfix : σ ⟨0, hn⟩ = ⟨0, hn⟩) : permP σ * eP = eP * permP σ := by
  have hswap : ∀ {a b : Fin n}, a ≠ ⟨0, hn⟩ → b ≠ ⟨0, hn⟩ → a < b →
      permP (Equiv.swap a b) * eP = eP * permP (Equiv.swap a b) := by
    intro a b ha0 _hb0 hab
    suffices hd : ∀ (k : ℕ) (a b : Fin n), 1 ≤ (a : ℕ) → (a : ℕ) < (b : ℕ) →
        (b : ℕ) - (a : ℕ) = k + 1 → permP (Equiv.swap a b) * eP = eP * permP (Equiv.swap a b) from
      hd ((b : ℕ) - (a : ℕ) - 1) a b (Nat.pos_of_ne_zero fun h ↦ ha0 (Fin.ext h)) hab (by omega)
    intro k; induction k with
    | zero =>
      intro a b ha1 hab hdiff; let i : Fin (n - 1) := ⟨a, by omega⟩
      rw [show Equiv.swap a b = transposition i by
          rw [transposition_eq_swap, show strand i = a from Fin.ext (by simp [i]),
            show strandSucc i = b from Fin.ext (by simp [i]; omega)],
        permP_transposition, (eP_comm_sP ha1).symm]
    | succ k ih =>
      intro a b ha1 hab hdiff; let i : Fin (n - 1) := ⟨a, by omega⟩; let a' : Fin n := strandSucc i
      have ha'b : a' < b := Fin.lt_def.mpr (by simp [a', i]; omega)
      have hs : Equiv.swap a b = transposition i * Equiv.swap a' b * transposition i := by
        rw [transposition_eq_swap, show strand i = a from Fin.ext (by simp [i])]; ext x
        simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> grind
      have hcomm_i : sP i * eP = eP * sP i := (eP_comm_sP ha1).symm
      calc permP (Equiv.swap a b) * eP
          = sP i * permP (Equiv.swap a' b) * (sP i * eP) := by
            rw [hs, permP_mul, permP_mul, permP_transposition]; simp only [mul_assoc]
        _ = sP i * (permP (Equiv.swap a' b) * eP) * sP i := by rw [hcomm_i]; simp only [mul_assoc]
        _ = (sP i * eP) * permP (Equiv.swap a' b) * sP i := by
            rw [ih a' b (by simp [a', i]) ha'b (by simp [a', i]; omega), ← mul_assoc (sP i)]
        _ = eP * permP (Equiv.swap a b) := by
            rw [hcomm_i, hs, permP_mul, permP_mul, permP_transposition]; simp only [mul_assoc]
  refine perm_induction_on_support (P := fun τ ↦ τ ⟨0, hn⟩ = ⟨0, hn⟩ → permP τ * eP = eP * permP τ)
    (fun _ ↦ by rw [permP_one, one_mul, mul_one]) (fun {a b τ} hab ha hb _ ih hf ↦ ?_) σ hfix
  have ha0 : a ≠ ⟨0, hn⟩ := fun h ↦ Equiv.Perm.mem_supportFinset_iff.mp ha (h ▸ hf)
  have hb0 : b ≠ ⟨0, hn⟩ := fun h ↦ Equiv.Perm.mem_supportFinset_iff.mp hb (h ▸ hf)
  have hsw : permP (Equiv.swap a b) * eP = eP * permP (Equiv.swap a b) := by
    rcases hab.lt_or_gt with h | h; · exact hswap ha0 hb0 h
    · rw [Equiv.swap_comm]; exact hswap hb0 ha0 h
  have hf' : τ ⟨0, hn⟩ = ⟨0, hn⟩ := by
    have := congrArg (Equiv.swap a b) hf
    rwa [← Equiv.Perm.mul_apply, ← mul_assoc, Equiv.swap_mul_self, one_mul,
      Equiv.swap_apply_of_ne_of_ne ha0.symm hb0.symm] at this
  rw [permP_mul, mul_assoc, hsw, ← mul_assoc, ih hf', mul_assoc]

private noncomputable def eHat {n : ℕ} (hn : 1 ≤ n) (j : Fin n) : PresentedMonoid (popovaRels n) :=
  permP (Equiv.swap ⟨0, hn⟩ j) * eP * permP (Equiv.swap ⟨0, hn⟩ j)

private lemma eHat_zero {n : ℕ} (hn : 1 ≤ n) : eHat hn ⟨0, hn⟩ = eP := by
  rw [eHat, Equiv.swap_self, show Equiv.refl (Fin n) = 1 from rfl, permP_one, one_mul, mul_one]

private lemma permP_mul_eHat {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    permP σ * eHat hn j = eHat hn (σ⁻¹ j) * permP σ := by
  let τ := Equiv.swap ⟨0, hn⟩ j * σ * Equiv.swap ⟨0, hn⟩ (σ⁻¹ j)
  have hfix : τ ⟨0, hn⟩ = ⟨0, hn⟩ := by
    change (Equiv.swap ⟨0, hn⟩ j) (σ ((Equiv.swap ⟨0, hn⟩ (σ.symm j)) ⟨0, hn⟩)) = ⟨0, hn⟩
    rw [Equiv.swap_apply_left, σ.apply_symm_apply, Equiv.swap_apply_right]
  have hp1 : permP σ * permP (Equiv.swap ⟨0, hn⟩ j) =
      permP (Equiv.swap ⟨0, hn⟩ (σ⁻¹ j)) * permP τ := by
    simpa only [permP_mul] using congrArg (permP (n := n))
      (show Equiv.swap ⟨0, hn⟩ j * σ = τ * Equiv.swap ⟨0, hn⟩ (σ⁻¹ j) by simp [τ, mul_assoc])
  have hp2 : permP (Equiv.swap ⟨0, hn⟩ j) =
      permP τ⁻¹ * permP (Equiv.swap ⟨0, hn⟩ (σ⁻¹ j)) * permP σ := by
    simpa only [permP_mul, mul_assoc] using (congrArg (permP (n := n))
      (show σ * Equiv.swap ⟨0, hn⟩ (σ⁻¹ j) * τ⁻¹ = Equiv.swap ⟨0, hn⟩ j by
        simp [τ, mul_inv_rev, mul_assoc])).symm
  have hinv : permP τ * permP τ⁻¹ = 1 := by rw [← permP_mul, inv_mul_cancel, permP_one]
  calc permP σ * eHat hn j
      = (permP σ * permP (Equiv.swap ⟨0, hn⟩ j)) * eP * permP (Equiv.swap ⟨0, hn⟩ j) := by
        simp only [eHat, mul_assoc]
    _ = permP (Equiv.swap ⟨0, hn⟩ (σ⁻¹ j)) * (permP τ * eP) *
          (permP τ⁻¹ * permP (Equiv.swap ⟨0, hn⟩ (σ⁻¹ j)) * permP σ) := by
        rw [hp1, ← hp2]; simp only [mul_assoc]
    _ = eHat hn (σ⁻¹ j) * permP σ := by
        rw [permP_comm_eP hn hfix]
        simp only [eHat, mul_assoc, ← mul_assoc (permP τ) (permP τ⁻¹), hinv, one_mul]

private lemma eHat_mul_self {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    eHat hn j * eHat hn j = eHat hn j := by
  have hinv : permP (Equiv.swap ⟨0, hn⟩ j) * permP (Equiv.swap ⟨0, hn⟩ j) = 1 := by
    rw [← permP_mul, Equiv.swap_mul_self, permP_one]
  calc eHat hn j * eHat hn j
      = permP (Equiv.swap ⟨0, hn⟩ j) * eP * (permP (Equiv.swap ⟨0, hn⟩ j) *
          permP (Equiv.swap ⟨0, hn⟩ j)) * eP * permP (Equiv.swap ⟨0, hn⟩ j) := by
        simp only [eHat, mul_assoc]
    _ = eHat hn j := by rw [hinv, mul_one, mul_assoc _ eP eP, eP_mul_eP]; rfl

private lemma eHat_base_pair {n : ℕ} (hn : 1 ≤ n) (hk : 0 < n - 1) :
    eHat hn (strand ⟨0, hk⟩) * eHat hn (strandSucc ⟨0, hk⟩) =
      eP * sP ⟨0, hk⟩ * eP * sP ⟨0, hk⟩ := by
  have h0 : strand ⟨0, hk⟩ = ⟨0, hn⟩ := Fin.ext (by simp)
  rw [h0, eHat_zero, eHat, show Equiv.swap ⟨0, hn⟩ (strandSucc ⟨0, hk⟩) = transposition ⟨0, hk⟩ by
    rw [transposition_eq_swap, h0], permP_transposition, ← mul_assoc, ← mul_assoc]

private lemma eHat_comm {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) :
    eHat hn i * eHat hn j = eHat hn j * eHat hn i := by
  rcases eq_or_ne i j with rfl | hij; · rfl
  obtain ⟨hk, σ, hσi, hσj, _⟩ := exists_conj_strand hij
  have h0 : strand ⟨0, hk⟩ = ⟨0, hn⟩ := Fin.ext (by simp)
  have hbase : eHat hn (strand ⟨0, hk⟩) * eHat hn (strandSucc ⟨0, hk⟩) =
      eHat hn (strandSucc ⟨0, hk⟩) * eHat hn (strand ⟨0, hk⟩) := by
    rw [eHat_base_pair hn hk, eP_in10a hk, h0, eHat_zero, eHat,
      show Equiv.swap ⟨0, hn⟩ (strandSucc ⟨0, hk⟩) = transposition ⟨0, hk⟩ by
        rw [transposition_eq_swap, h0], permP_transposition, eP_in10b hk]
  have hinv : permP σ⁻¹ * permP σ = 1 := by rw [← permP_mul, mul_inv_cancel, permP_one]
  have hti : permP σ⁻¹ * eHat hn (strand ⟨0, hk⟩) = eHat hn i * permP σ⁻¹ := by
    rw [permP_mul_eHat, inv_inv, hσi]
  have htj : permP σ⁻¹ * eHat hn (strandSucc ⟨0, hk⟩) = eHat hn j * permP σ⁻¹ := by
    rw [permP_mul_eHat, inv_inv, hσj]
  rw [conj_pair hinv hti htj, hbase, ← conj_pair hinv htj hti]

private lemma symmInvToPopova_rel {n : ℕ} (hn : 1 ≤ n) {a b : FreeMonoid (SymmInvGen n)}
    (h : symmInvRels n a b) :
    FreeMonoid.lift (Sum.elim sP (eHat hn)) a = FreeMonoid.lift (Sum.elim sP (eHat hn)) b := by
  have hinv_t (i : Fin (n - 1)) : (transposition i)⁻¹ = transposition i :=
    inv_eq_of_mul_eq_one_right (transposition_mul_self i)
  cases h with
  | in1 i => simp [sP_mul_sP]
  | in2 h => exact sP_comm h
  | in3 h => exact sP_braid h
  | in4 i => exact eHat_mul_self hn i
  | in5 i j => exact eHat_comm hn i j
  | @in6 i j hj1 hj2 =>
    have h := permP_mul_eHat hn (transposition i) j
    rwa [permP_transposition, hinv_t, transposition_eq_swap,
      Equiv.swap_apply_of_ne_of_ne hj1 hj2] at h
  | in7 i =>
    have h := permP_mul_eHat hn (transposition i) (strand i)
    rwa [permP_transposition, hinv_t, transposition_apply_strand] at h
  | in8 i =>
    have hne : strand i ≠ strandSucc i := fun h ↦ by have := congrArg Fin.val h; simp at this
    obtain ⟨hk, σ, hσa, hσb, hconj⟩ := exists_conj_strand hne
    have hta : permP σ⁻¹ * eHat hn (strand ⟨0, hk⟩) = eHat hn (strand i) * permP σ⁻¹ := by
      rw [permP_mul_eHat, inv_inv, hσa]
    have htb : permP σ⁻¹ * eHat hn (strandSucc ⟨0, hk⟩) = eHat hn (strandSucc i) * permP σ⁻¹ := by
      rw [permP_mul_eHat, inv_inv, hσb]
    have hs : sP i = permP σ⁻¹ * sP ⟨0, hk⟩ * permP σ := by
      simpa only [permP_transposition, permP_mul, mul_assoc] using congrArg permP
        (show transposition i = σ * transposition ⟨0, hk⟩ * σ⁻¹ by
          rwa [← transposition_eq_swap] at hconj)
    have hbase : eHat hn (strand ⟨0, hk⟩) * eHat hn (strandSucc ⟨0, hk⟩) * sP ⟨0, hk⟩ =
        eHat hn (strand ⟨0, hk⟩) * eHat hn (strandSucc ⟨0, hk⟩) := by
      rw [eHat_base_pair hn hk, mul_assoc _ (sP ⟨0, hk⟩) (sP ⟨0, hk⟩), sP_mul_sP, mul_one]
      exact (eP_in10a hk).symm
    simp only [map_mul, FreeMonoid.lift_eval_of, Sum.elim_inr, Sum.elim_inl]
    exact conj_absorb (by rw [← permP_mul, mul_inv_cancel, permP_one])
      (by rw [← permP_mul, inv_mul_cancel, permP_one]) hta htb hs hbase

private noncomputable def symmInvToPopova (n : ℕ) (hn : 1 ≤ n) :
    PresentedMonoid (symmInvRels n) →* PresentedMonoid (popovaRels n) :=
  PresentedMonoid.lift (Sum.elim sP (eHat hn)) (fun _ _ h ↦ symmInvToPopova_rel hn h)

private lemma popovaToSymmInv_permP {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) :
    popovaToSymmInv n hn (permP σ) = permLift σ := by
  obtain ⟨ω, rfl⟩ := (permCoxeterSystem n).wordProd_surjective σ
  rw [permCoxeterSystem_wordProd]; induction ω with
  | nil => simp [permP_one, permLift_one]
  | cons i ω ih =>
    rw [List.map_cons, List.prod_cons, permP_mul, permLift_mul, map_mul, ih, permP_transposition,
      permLift_transposition]; rfl

private lemma popova_roundtrip {n : ℕ} (hn : 1 ≤ n) :
    (symmInvToPopova n hn).comp (popovaToSymmInv n hn) = MonoidHom.id _ := by
  ext g; rcases g with i | ⟨⟩; · rfl
  · simp [symmInvToPopova, popovaToSymmInv, popovaToSymmInvGen, eBar, eP, eHat_zero]

private lemma symmInv_roundtrip {n : ℕ} (hn : 1 ≤ n) :
    (popovaToSymmInv n hn).comp (symmInvToPopova n hn) = MonoidHom.id _ := by
  ext g; rcases g with i | j; · rfl
  · change popovaToSymmInv n hn (eHat hn j) = eBar j
    rw [eHat, map_mul, map_mul, popovaToSymmInv_permP, show popovaToSymmInv n hn eP = eBar ⟨0, hn⟩
      from rfl, permLift_mul_eBar, Equiv.swap_inv, Equiv.swap_apply_left, mul_assoc,
      ← permLift_mul, Equiv.swap_mul_self, permLift_one, mul_one]

/-- Canonical monoid isomorphism between `PresentedMonoid (popovaRels n)` and $\mathcal{I}_n$. -/
noncomputable def popovaMulEquiv (n : ℕ) (hn : 1 ≤ n) :
    PresentedMonoid (popovaRels n) ≃* SymmetricInverseMonoid n :=
  (MonoidHom.toMulEquiv (popovaToSymmInv n hn) (symmInvToPopova n hn)
    (popova_roundtrip hn) (symmInv_roundtrip hn)).trans (presentedMulEquiv n)

@[simp, grind =] lemma popovaMulEquiv_of (n : ℕ) (hn : 1 ≤ n) (g : PopovaGen n) :
    popovaMulEquiv n hn (PresentedMonoid.of (popovaRels n) g) = popovaEval n hn g := by
  rcases g with i | u
  · simp [popovaMulEquiv, popovaToSymmInv, popovaToSymmInvGen, sBar]
  · cases u; simp [popovaMulEquiv, popovaToSymmInv, popovaToSymmInvGen, eBar]

private lemma lift_popovaEval_eq_comp {n : ℕ} (hn : 1 ≤ n) (w : FreeMonoid (PopovaGen n)) :
    FreeMonoid.lift (popovaEval n hn) w =
      popovaMulEquiv n hn (PresentedMonoid.mk (popovaRels n) w) := by
  induction w with
  | one => simp
  | of g => rw [FreeMonoid.lift_eval_of]; exact (popovaMulEquiv_of n hn g).symm
  | mul u v ihu ihv => rw [map_mul, map_mul, map_mul, ihu, ihv]

@[simp, grind =] lemma popovaMulEquiv_apply (n : ℕ) (hn : 1 ≤ n) (w : FreeMonoid (PopovaGen n)) :
    popovaMulEquiv n hn (PresentedMonoid.mk (popovaRels n) w) =
      FreeMonoid.lift (popovaEval n hn) w :=
  (lift_popovaEval_eq_comp hn w).symm

/-- Surjectivity of `FreeMonoid.lift (popovaEval n hn)` onto $\mathcal{I}_n$ ($n \ge 1$). -/
theorem surjective_lift_popovaEval (n : ℕ) (hn : 1 ≤ n) :
    Function.Surjective (FreeMonoid.lift (popovaEval n hn)) := fun α ↦ by
  obtain ⟨q, rfl⟩ := (popovaMulEquiv n hn).surjective α
  obtain ⟨w, rfl⟩ := PresentedMonoid.surjective_mk q; exact ⟨w, lift_popovaEval_eq_comp hn w⟩

/-- Kernel characterization of Popova's presentation of $\mathcal{I}_n$ ($n \ge 1$). -/
theorem lift_popovaEval_eq_iff (n : ℕ) (hn : 1 ≤ n) (u v : FreeMonoid (PopovaGen n)) :
    FreeMonoid.lift (popovaEval n hn) u = FreeMonoid.lift (popovaEval n hn) v ↔
      conGen (popovaRels n) u v := by
  rw [lift_popovaEval_eq_comp hn, lift_popovaEval_eq_comp hn, ← PresentedMonoid.mk_eq_mk_iff]
  exact ⟨fun h ↦ (popovaMulEquiv n hn).injective h, congrArg (popovaMulEquiv n hn)⟩

end PopovaPresentation
end SymmetricInverseMonoid

end PaperLib
