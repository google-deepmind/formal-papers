module

public import PaperLib.InformationTheory.Coding.SingletonBound

import Mathlib.Data.Finset.Powerset

/-!
# Linear Array Codes, MDS Array Codes, Exact Repair, the Cut-Set Bound, and MSR Codes

This module develops reusable Layer 3 foundations for distributed-storage **linear array codes**
over arbitrary fields, finite node index sets `ν`, and finite subpacket coordinate sets `α`.
A linear array code is modeled directly as an `F`-linear submodule `LinearArrayCode F ν α` of
`ν → (α → F)`, equipped with:

* Flattening linear equivalence `TauCeti.arrayFlattenLinearEquiv : (ν → (α → F)) ≃ₗ[F] (ν × α → F)`,
  scalar-subpacket collapse `TauCeti.arrayScalarEquiv`, and block parity-check codes
  `TauCeti.arrayCheckedBy`.
* Simultaneous node and subpacket coordinate relabeling `TauCeti.arrayEquiv` and node-only
  reindexing `TauCeti.arrayReindex`, together with node-level shortening `TauCeti.arrayShorten`.
* **Maximum Distance Separable (MDS) array codes** (`TauCeti.IsMDSArrayCode`), with exact
  dimension `k * Fintype.card α`, node-level minimum Hamming distance `Fintype.card ν - k + 1`,
  `r`-erasure and block parity-check invertibility characterizations, scalar `IsMDS` equivalence
  when `Unique α`, and invariance under relabeling and node shortening.
* **Exact repair** (`TauCeti.HasExactRepair`) and **linear exact repair**
  (`TauCeti.HasLinearRepair`) from `d` helper nodes, together with proofs (under standard Lean
  axioms) of the
  **Dimakis et al. cut-set bound** `(d - k + 1) * ∑ i : D, β i ≥ d * Fintype.card α` both for
  linear repair over arbitrary fields (`TauCeti.IsMDSArrayCode.linear_cutSet_bound`) and for
  arbitrary (possibly nonlinear) exact repair over finite fields
  (`TauCeti.IsMDSArrayCode.cutSet_bound`).
* **Minimum Storage Regenerating (MSR) codes** (`TauCeti.IsMSRCode`), proving cut-set optimality
  against all exact-repair schemes, relabeling invariance, and closure under node shortening when
  the per-helper download profile is uniform.
* Concrete domain witnesses over every field: the `(3, 1)` repetition array code of
  subpacketization `2` as an explicit MSR code (`TauCeti.exists_isMSRCode_fin_three_fin_two`),
  together with negative non-tautology witnesses separating nonzero array codes from MDS array codes
  and MDS array codes from MSR codes.

## Main declarations

* `TauCeti.LinearArrayCode`, `TauCeti.arrayFlattenLinearEquiv`, `TauCeti.arrayScalarEquiv`,
  `TauCeti.arrayEquiv`, `TauCeti.arrayReindex`, `TauCeti.arrayShorten`, `TauCeti.arrayCheckedBy`.
* `TauCeti.IsMDSArrayCode`, `TauCeti.IsMDSArrayCode.finrank_eq`,
  `TauCeti.IsMDSArrayCode.hammingMinDist_eq`,
  `TauCeti.isMDSArrayCode_iff_finrank_and_erase_zero`,
  `TauCeti.isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective`,
  `TauCeti.isMDSArrayCode_iff_isMDS_of_unique`, `TauCeti.IsMDSArrayCode.arrayShorten`.
* `TauCeti.HasExactRepair`, `TauCeti.HasLinearRepair`,
  `TauCeti.IsMDSArrayCode.linear_cutSet_bound`, `TauCeti.IsMDSArrayCode.cutSet_bound`,
  `TauCeti.IsMDSArrayCode.rat_cutSet_bound`.
* `TauCeti.IsMSRCode`, `TauCeti.IsMSRCode.optimal_of_hasExactRepair`,
  `TauCeti.IsMDSArrayCode.arrayShorten_isMSRCode_of_uniform`.
* `TauCeti.exists_isMSRCode_fin_three_fin_two`, `TauCeti.exists_ne_bot_not_isMDSArrayCode`,
  `TauCeti.exists_isMDSArrayCode_not_isMSRCode`.

## References

* Ningning Wang, Guodong Li, Sihuang Hu, Min Ye, *Constructing MSR codes with subpacketization
  $2^{n/3}$ for $k+1$ helper nodes*, arXiv:2208.04159 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace TauCeti

/-! ### Linear array codes, flattening, coordinate equivalences, and parity-check matrices -/

section BasicArrayCodes

variable (F ν α : Type*) [Semiring F]

/-- A linear array code over semiring `F` across nodes `ν` with subpacket coordinates `α` is an
`F`-linear submodule of `ν → (α → F)`. -/
abbrev LinearArrayCode := Submodule F (ν → (α → F))

/-- Flattening `F`-linear isomorphism `(ν → (α → F)) ≃ₗ[F] (ν × α → F)` sending `c` to
`fun p ↦ c p.1 p.2`. -/
def arrayFlattenLinearEquiv : (ν → (α → F)) ≃ₗ[F] (ν × α → F) where
  toFun := Function.uncurry
  invFun := Function.curry
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Defining constructor equation for `arrayFlattenLinearEquiv`. -/
theorem arrayFlattenLinearEquiv_def :
    arrayFlattenLinearEquiv F ν α =
      { toFun := Function.uncurry
        invFun := Function.curry
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

variable {F ν α}

/-- Forward evaluation of `arrayFlattenLinearEquiv`. -/
@[simp, grind =]
theorem arrayFlattenLinearEquiv_apply (c : ν → (α → F)) (p : ν × α) :
    arrayFlattenLinearEquiv F ν α c p = c p.1 p.2 := rfl

/-- Inverse evaluation of `arrayFlattenLinearEquiv`. -/
@[simp, grind =]
theorem arrayFlattenLinearEquiv_symm_apply (x : ν × α → F) (i : ν) (a : α) :
    (arrayFlattenLinearEquiv F ν α).symm x i a = x (i, a) := rfl

variable (F ν α)

/-- Canonical `F`-linear equivalence identifying scalar arrays over a `Unique` subpacket type
`α` with ordinary vectors `ν → F`. -/
def arrayScalarEquiv [Unique α] : (ν → (α → F)) ≃ₗ[F] (ν → F) where
  toFun c i := c i default
  invFun x i _ := x i
  left_inv c := by ext i a; rw [Subsingleton.elim a default]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit constructor equation for `arrayScalarEquiv`. -/
theorem arrayScalarEquiv_def [Unique α] :
    arrayScalarEquiv F ν α =
      { toFun := fun c i ↦ c i default
        invFun := fun x i _ ↦ x i
        left_inv := fun c ↦ by ext i a; rw [Subsingleton.elim a default]
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

variable {F ν α}

/-- Forward evaluation of `arrayScalarEquiv`. -/
@[simp, grind =]
theorem arrayScalarEquiv_apply [Unique α] (c : ν → (α → F)) (i : ν) :
    arrayScalarEquiv F ν α c i = c i default := rfl

/-- Inverse evaluation of `arrayScalarEquiv`. -/
@[simp, grind =]
theorem arrayScalarEquiv_symm_apply [Unique α] (x : ν → F) (i : ν) (a : α) :
    (arrayScalarEquiv F ν α).symm x i a = x i := rfl

variable (F)

/-- Simultaneous node and subpacket coordinate relabeling equivalence
`(ν → (α → F)) ≃ₗ[F] (κ → (β → F))` induced by `eν : κ ≃ ν` and `eα : β ≃ α`. -/
def arrayEquiv {κ β : Type*} (eν : κ ≃ ν) (eα : β ≃ α) :
    (ν → (α → F)) ≃ₗ[F] (κ → (β → F)) where
  toFun c j b := c (eν j) (eα b)
  invFun y i a := y (eν.symm i) (eα.symm a)
  left_inv c := by ext i a; simp
  right_inv y := by ext j b; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Explicit constructor equation for `arrayEquiv`. -/
theorem arrayEquiv_def {κ β : Type*} (eν : κ ≃ ν) (eα : β ≃ α) :
    arrayEquiv F eν eα =
      { toFun := fun c j b ↦ c (eν j) (eα b)
        invFun := fun y i a ↦ y (eν.symm i) (eα.symm a)
        left_inv := fun c ↦ by ext i a; simp
        right_inv := fun y ↦ by ext j b; simp
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

variable {F}

/-- Forward evaluation of `arrayEquiv`. -/
@[simp, grind =]
theorem arrayEquiv_apply {κ β : Type*} (eν : κ ≃ ν) (eα : β ≃ α)
    (c : ν → (α → F)) (j : κ) (b : β) :
    arrayEquiv F eν eα c j b = c (eν j) (eα b) := rfl

/-- Inverse evaluation of `arrayEquiv`. -/
@[simp, grind =]
theorem arrayEquiv_symm_apply {κ β : Type*} (eν : κ ≃ ν) (eα : β ≃ α)
    (y : κ → (β → F)) (i : ν) (a : α) :
    (arrayEquiv F eν eα).symm y i a = y (eν.symm i) (eα.symm a) := rfl

/-- Relabeling along identity equivalences is the identity map. -/
@[simp]
theorem arrayEquiv_refl :
    arrayEquiv F (Equiv.refl ν) (Equiv.refl α) = LinearEquiv.refl F (ν → (α → F)) := by
  ext c i a; rfl

/-- Composition of `arrayEquiv` maps in contravariant order. -/
@[simp]
theorem arrayEquiv_trans {κ β γ δ : Type*}
    (eν : κ ≃ ν) (eα : β ≃ α) (fν : γ ≃ κ) (fα : δ ≃ β) :
    (arrayEquiv F eν eα).trans (arrayEquiv F fν fα) =
      arrayEquiv F (fν.trans eν) (fα.trans eα) := by
  ext c k d; rfl

/-- Node-only reindexing of a linear array code along `eν : κ ≃ ν`. -/
noncomputable def arrayReindex {κ : Type*} (C : LinearArrayCode F ν α) (eν : κ ≃ ν) :
    LinearArrayCode F κ α :=
  C.map (arrayEquiv F eν (Equiv.refl α)).toLinearMap

/-- Defining formula for `arrayReindex`. -/
theorem arrayReindex_def {κ : Type*} (C : LinearArrayCode F ν α) (eν : κ ≃ ν) :
    arrayReindex C eν = C.map (arrayEquiv F eν (Equiv.refl α)).toLinearMap := rfl

/-- Membership characterization for `arrayReindex`. -/
@[simp, grind =]
theorem mem_arrayReindex {κ : Type*} {C : LinearArrayCode F ν α} {eν : κ ≃ ν}
    {y : κ → (α → F)} :
    y ∈ arrayReindex C eν ↔ ∃ c ∈ C, ∀ j, c (eν j) = y j := by
  rw [arrayReindex_def, Submodule.mem_map]
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨c, hc, fun _ ↦ rfl⟩
  · rintro ⟨c, hc, hcy⟩
    refine ⟨c, hc, ?_⟩
    ext j a
    exact congrFun (hcy j) a

/-- Reindexing nodes along `Equiv.refl` leaves the array code unchanged. -/
@[simp]
theorem arrayReindex_refl (C : LinearArrayCode F ν α) :
    arrayReindex C (Equiv.refl ν) = C := by
  ext c
  simp only [mem_arrayReindex, Equiv.refl_apply]
  exact ⟨fun ⟨c₁, hc₁, h⟩ ↦ (funext h) ▸ hc₁, fun hc ↦ ⟨c, hc, fun _ ↦ rfl⟩⟩

/-- Node shortening of an array code `C` to a node subset `S`, keeping restrictions `c|_S` of
codewords vanishing on `Sᶜ`. -/
noncomputable def arrayShorten (C : LinearArrayCode F ν α) (S : Set ν) :
    LinearArrayCode F S α :=
  (C ⊓ Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule F (α → F))).map
    (LinearMap.funLeft F (α → F) (Subtype.val : S → ν))

/-- Defining formula for `arrayShorten`. -/
theorem arrayShorten_def (C : LinearArrayCode F ν α) (S : Set ν) :
    arrayShorten C S =
      (C ⊓ Submodule.pi Sᶜ fun _ ↦ (⊥ : Submodule F (α → F))).map
        (LinearMap.funLeft F (α → F) (Subtype.val : S → ν)) := rfl

/-- Membership characterization for `arrayShorten`. -/
@[simp, grind =]
theorem mem_arrayShorten {C : LinearArrayCode F ν α} {S : Set ν} {y : S → (α → F)} :
    y ∈ arrayShorten C S ↔ ∃ c ∈ C, (∀ i ∉ S, c i = 0) ∧ ∀ j : S, c j.val = y j := by
  rw [arrayShorten_def, Submodule.mem_map]
  simp only [Submodule.mem_inf, Submodule.mem_pi, Submodule.mem_bot, Set.mem_compl_iff,
    and_assoc]
  constructor
  · rintro ⟨c, hc, h0, hcy⟩
    exact ⟨c, hc, h0, fun j ↦ congrFun hcy j⟩
  · rintro ⟨c, hc, h0, hcy⟩
    exact ⟨c, hc, h0, funext hcy⟩

end BasicArrayCodes

section ParityCheckArrayCodes

variable {F ν α ρ : Type*} [Field F] [Fintype ν] [Fintype α]

/-- Linear array code defined by a block parity-check matrix `H : Matrix ρ (ν × α) F`, consisting
of all arrays `c` whose flattened vector `arrayFlattenLinearEquiv F ν α c` has zero syndrome
under `H`. -/
def arrayCheckedBy (H : Matrix ρ (ν × α) F) : LinearArrayCode F ν α :=
  H.checkedBy.comap (arrayFlattenLinearEquiv F ν α).toLinearMap

/-- Defining equation for `arrayCheckedBy`. -/
theorem arrayCheckedBy_def (H : Matrix ρ (ν × α) F) :
    arrayCheckedBy H = H.checkedBy.comap (arrayFlattenLinearEquiv F ν α).toLinearMap := rfl

/-- An array belongs to `arrayCheckedBy H` if and only if its flattened vector satisfies
`H *ᵥ x = 0`. -/
@[simp, grind =]
theorem mem_arrayCheckedBy_iff {H : Matrix ρ (ν × α) F} {c : ν → (α → F)} :
    c ∈ arrayCheckedBy H ↔ H *ᵥ (arrayFlattenLinearEquiv F ν α c) = 0 := by
  rw [arrayCheckedBy_def, Submodule.mem_comap, LinearEquiv.coe_toLinearMap,
      Matrix.mem_checkedBy_iff]

/-- Dimension of the linear array code checked by `H`. -/
@[simp]
theorem finrank_arrayCheckedBy (H : Matrix ρ (ν × α) F) :
    Module.finrank F (arrayCheckedBy H) = Fintype.card ν * Fintype.card α - H.rank := by
  have hmap : (arrayCheckedBy H).map (arrayFlattenLinearEquiv F ν α).toLinearMap = H.checkedBy :=
    Submodule.map_comap_eq_of_surjective (arrayFlattenLinearEquiv F ν α).surjective _
  have hfin : Module.finrank F (arrayCheckedBy H) = Module.finrank F H.checkedBy := by
    rw [← hmap, LinearEquiv.finrank_map_eq]
  rw [hfin, Matrix.finrank_checkedBy, Fintype.card_prod]

/-- Reindexing the rows of `H` along an equivalence leaves `arrayCheckedBy H` unchanged. -/
theorem arrayCheckedBy_submatrix_row_equiv {ρ' : Type*} (H : Matrix ρ (ν × α) F)
    (eρ : ρ' ≃ ρ) :
    arrayCheckedBy (H.submatrix eρ id) = arrayCheckedBy H := by
  ext c
  rw [mem_arrayCheckedBy_iff, mem_arrayCheckedBy_iff]
  constructor
  · intro h
    ext r
    have h0 := congrFun h (eρ.symm r)
    simpa [Matrix.mulVec, dotProduct] using h0
  · intro h
    ext r'
    have h0 := congrFun h (eρ r')
    simpa [Matrix.mulVec, dotProduct] using h0

/-- Relabeling node and subpacket columns of `H` along `eν.prodCongr eα` transports
`arrayCheckedBy H` along `arrayEquiv F eν eα`. -/
theorem arrayCheckedBy_submatrix_prodCongr {κ β : Type*} [Fintype κ] [Fintype β]
    (H : Matrix ρ (ν × α) F) (eν : κ ≃ ν) (eα : β ≃ α) :
    arrayCheckedBy (H.submatrix id (eν.prodCongr eα)) =
      (arrayCheckedBy H).map (arrayEquiv F eν eα).toLinearMap := by
  ext y
  rw [mem_arrayCheckedBy_iff, Submodule.mem_map_equiv]
  change (H.submatrix id (eν.prodCongr eα)) *ᵥ (arrayFlattenLinearEquiv F κ β y) = 0 ↔
    (arrayFlattenLinearEquiv F ν α) ((arrayEquiv F eν eα).symm y) ∈ H.checkedBy
  rw [Matrix.mem_checkedBy_iff]
  have heq : (arrayFlattenLinearEquiv F ν α) ((arrayEquiv F eν eα).symm y) =
      (arrayFlattenLinearEquiv F κ β y) ∘ (eν.prodCongr eα).symm := by
    ext ⟨i, a⟩
    rfl
  have hsub := Matrix.submatrix_mulVec_equiv H (arrayFlattenLinearEquiv F κ β y) (Equiv.refl ρ)
    (eν.prodCongr eα)
  simp only [Equiv.coe_refl, Function.comp_id] at hsub
  rw [heq, hsub]

end ParityCheckArrayCodes

/-! ### MDS array codes and their characterizations -/

section MDSArrayCodes

variable {F ν α : Type*} [Field F] [Fintype ν]

/-- A linear array code `C : LinearArrayCode F ν α` is an `(n, k)` **MDS array code**
(`n = Fintype.card ν`) if `k ≤ Fintype.card ν` and restriction to every `k`-subset `s ⊆ ν`
of nodes is a bijection `C → (s → α → F)`. -/
def IsMDSArrayCode (C : LinearArrayCode F ν α) (k : ℕ) : Prop :=
  k ≤ Fintype.card ν ∧
    ∀ s : Set ν, s.ncard = k → Function.Bijective (fun c : C ↦ fun i : s ↦ c.val i)

/-- Defining conjunction for `IsMDSArrayCode`. -/
theorem isMDSArrayCode_def (C : LinearArrayCode F ν α) (k : ℕ) :
    IsMDSArrayCode C k ↔
      k ≤ Fintype.card ν ∧
        ∀ s : Set ν, s.ncard = k → Function.Bijective (fun c : C ↦ fun i : s ↦ c.val i) :=
  Iff.rfl

/-- An `(n, k)` MDS array code satisfies `k ≤ Fintype.card ν`. -/
theorem IsMDSArrayCode.le_card {C : LinearArrayCode F ν α} {k : ℕ} (h : IsMDSArrayCode C k) :
    k ≤ Fintype.card ν := h.1

/-- Restriction of an `(n, k)` MDS array code to any `k`-subset of nodes is bijective. -/
theorem IsMDSArrayCode.bijective_restrict {C : LinearArrayCode F ν α} {k : ℕ}
    (h : IsMDSArrayCode C k) {s : Set ν} (hs : s.ncard = k) :
    Function.Bijective (fun c : C ↦ fun i : s ↦ c.val i) := h.2 s hs

/-- Linear equivalence identifying an `(n, k)` MDS array code with `s → (α → F)` for any
`k`-subset `s` of nodes. -/
noncomputable def IsMDSArrayCode.equiv {C : LinearArrayCode F ν α} {k : ℕ}
    (h : IsMDSArrayCode C k) {s : Set ν} (hs : s.ncard = k) : C ≃ₗ[F] (s → (α → F)) :=
  LinearEquiv.ofBijective ((LinearMap.funLeft F (α → F) (Subtype.val : s → ν)).domRestrict C)
    (h.bijective_restrict hs)

/-- Forward evaluation of `IsMDSArrayCode.equiv`. -/
@[simp, grind =]
theorem IsMDSArrayCode.equiv_apply {C : LinearArrayCode F ν α} {k : ℕ}
    (h : IsMDSArrayCode C k) {s : Set ν} (hs : s.ncard = k) (c : C) (i : s) :
    h.equiv hs c i = c.val i.val := rfl

/-- Recovering values on nodes in `s` after decoding from `s` returns the input values. -/
@[simp, grind =]
theorem IsMDSArrayCode.equiv_symm_apply {C : LinearArrayCode F ν α} {k : ℕ}
    (h : IsMDSArrayCode C k) {s : Set ν} (hs : s.ncard = k) (v : s → (α → F)) (i : s) :
    ((h.equiv hs).symm v).val i.val = v i :=
  congrFun ((h.equiv hs).apply_symm_apply v) i

omit [Fintype ν] in
private lemma finrank_set_fun [Fintype α] [Finite ν] (s : Set ν) {k : ℕ} (hs : s.ncard = k) :
    Module.finrank F (s → (α → F)) = k * Fintype.card α := by
  classical
  have hs_fin : @Fintype.card s (Fintype.ofFinite s) = k := by
    rwa [@Set.fintypeCard_eq_ncard _ s (Fintype.ofFinite s)]
  let e : s ≃ Fin k := @Fintype.equivFinOfCardEq s (Fintype.ofFinite s) k hs_fin
  rw [← (LinearEquiv.funCongrLeft F (α → F) e).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_fin, smul_eq_mul, Module.finrank_fintype_fun_eq_card]

/-- Every `(n, k)` MDS array code with finite subpacket type `α` has dimension
`k * Fintype.card α`. -/
theorem IsMDSArrayCode.finrank_eq [Fintype α] {C : LinearArrayCode F ν α} {k : ℕ}
    (h : IsMDSArrayCode C k) : Module.finrank F C = k * Fintype.card α := by
  have hk : k ≤ (Set.univ : Set ν).ncard := by
    simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using h.le_card
  obtain ⟨s, -, hs⟩ := Set.exists_subset_card_eq hk
  rw [(h.equiv hs).finrank_eq, finrank_set_fun s hs]

/-- Codewords of an `(n, k)` MDS array code vanishing outside any failure set of size `≤ n - k`
are identically zero. -/
theorem IsMDSArrayCode.eq_zero_of_forall_notMem_eq_zero {C : LinearArrayCode F ν α} {k : ℕ}
    (h : IsMDSArrayCode C k) {Fset : Set ν} (hF : Fset.ncard ≤ Fintype.card ν - k)
    {c : ν → (α → F)} (hc : c ∈ C) (hc0 : ∀ i ∉ Fset, c i = 0) : c = 0 := by
  have hk : k ≤ Fsetᶜ.ncard := by
    have hsum := Set.ncard_add_ncard_compl Fset
    have hle := h.le_card
    rw [Nat.card_eq_fintype_card] at hsum
    omega
  obtain ⟨s, hs_sub, hs_card⟩ := Set.exists_subset_card_eq hk
  have hinj := (h.bijective_restrict hs_card).1
  have hzero : (⟨c, hc⟩ : C) = 0 := hinj (by
    ext i a
    exact congrFun (hc0 i.val (hs_sub i.property)) a)
  exact congrArg Subtype.val hzero

/-- Dimension-and-erasure characterization of `(n, k)` MDS array codes. -/
theorem isMDSArrayCode_iff_finrank_and_erase_zero [Fintype α]
    (C : LinearArrayCode F ν α) (k : ℕ) :
    IsMDSArrayCode C k ↔
      k ≤ Fintype.card ν ∧ Module.finrank F C = k * Fintype.card α ∧
        ∀ Fset : Set ν, Fset.ncard = Fintype.card ν - k →
          ∀ c ∈ C, (∀ i ∉ Fset, c i = 0) → c = 0 := by
  constructor
  · intro h
    refine ⟨h.le_card, h.finrank_eq, fun Fset hF c hc hc0 ↦ ?_⟩
    exact h.eq_zero_of_forall_notMem_eq_zero hF.le hc hc0
  · rintro ⟨hk, hdim, herase⟩
    refine ⟨hk, fun s hs ↦ ?_⟩
    let f : C →ₗ[F] (s → (α → F)) :=
      (LinearMap.funLeft F (α → F) (Subtype.val : s → ν)).domRestrict C
    have hf_inj : Function.Injective f := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      have hsc : sᶜ.ncard = Fintype.card ν - k := by
        have hsum := Set.ncard_add_ncard_compl s
        rw [Nat.card_eq_fintype_card, hs] at hsum
        omega
      refine Subtype.ext (herase sᶜ hsc c.val c.property fun i hi ↦ ?_)
      have his : i ∈ s := by simpa using hi
      exact congrFun hc ⟨i, his⟩
    have hfin : Module.finrank F C = Module.finrank F (s → (α → F)) := by
      rw [hdim, finrank_set_fun s hs]
    exact ⟨hf_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp hf_inj⟩

private lemma mulVec_arrayFlatten_eq_submatrix_mulVec {ρ : Type*} [Fintype α]
    (H : Matrix ρ (ν × α) F) (Fset : Finset ν) (c : ν → (α → F))
    (hc0 : ∀ i ∉ Fset, c i = 0) :
    H *ᵥ arrayFlattenLinearEquiv F ν α c =
      H.submatrix id (fun p : Fset × α ↦ (p.1.val, p.2)) *ᵥ fun p ↦ c p.1.val p.2 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc
    (∑ i : ν, ∑ a : α, H r (i, a) * arrayFlattenLinearEquiv F ν α c (i, a))
        = ∑ i ∈ Fset, ∑ a : α, H r (i, a) * c i a := by
          refine (Finset.sum_subset (Finset.subset_univ Fset) fun i _ hi ↦ ?_).symm
          simp [hc0 i hi]
    _ = ∑ i : Fset, ∑ a : α, H r (i.val, a) * c i.val a := (Finset.sum_coe_sort Fset _).symm

/-- Parity-check block injectivity characterization of `(n, k)` MDS array codes for a matrix `H`
with `(Fintype.card ν - k) * Fintype.card α` rows. -/
theorem isMDSArrayCode_iff_arrayCheckedBy_submatrix_injective [Fintype α]
    {ρ : Type*} [Fintype ρ] (H : Matrix ρ (ν × α) F) (k : ℕ)
    (hk : k ≤ Fintype.card ν) (hρ : Fintype.card ρ = (Fintype.card ν - k) * Fintype.card α) :
    IsMDSArrayCode (arrayCheckedBy H) k ↔
      ∀ Fset : Finset ν, Fset.card = Fintype.card ν - k →
        Function.Injective
          (H.submatrix id (fun p : Fset × α ↦ (p.1.val, p.2))).mulVecLin := by
  classical
  rw [isMDSArrayCode_iff_finrank_and_erase_zero]
  constructor
  · rintro ⟨-, -, herase⟩ Fset hF
    rw [injective_iff_map_eq_zero]
    intro x hx
    let c : ν → (α → F) := fun i a ↦ if hi : i ∈ Fset then x (⟨i, hi⟩, a) else 0
    have hc_mem : c ∈ arrayCheckedBy H := by
      rw [mem_arrayCheckedBy_iff,
        mulVec_arrayFlatten_eq_submatrix_mulVec H Fset c fun i hi ↦ by ext a; simp [c, hi]]
      have hce : (fun p : Fset × α ↦ c p.1.val p.2) = x := by
        ext ⟨i, a⟩
        simp [c, i.property]
      rw [hce]
      exact hx
    have hFset : (Fset : Set ν).ncard = Fintype.card ν - k := by
      rwa [Set.ncard_coe_finset]
    have hc0 : c = 0 := herase Fset hFset c hc_mem fun i hi ↦ by
      ext a
      exact dite_eq_right_iff.mpr fun hmem ↦ absurd hmem hi
    ext ⟨i, a⟩
    simpa [c, i.property] using congrFun (congrFun hc0 i.val) a
  · intro hinj
    have hsub_rk : Fintype.card ρ ≤ H.rank := by
      have hr : Fintype.card ν - k ≤ (Set.univ : Set ν).ncard := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]
        omega
      obtain ⟨S, -, hS⟩ := Set.exists_subset_card_eq hr
      let Fset : Finset ν := S.toFinset
      have hF : Fset.card = Fintype.card ν - k := by
        simpa [Fset, Set.ncard_eq_toFinset_card'] using hS
      have hlin := hinj Fset hF
      let Hsub : Matrix ρ (Fset × α) F := H.submatrix id (fun p : Fset × α ↦ (p.1.val, p.2))
      have hcard_col : Fintype.card (Fset × α) = Fintype.card ρ := by
        rw [Fintype.card_prod, Fintype.card_coe, hF, hρ]
      have hrank_sub : Hsub.rank = Fintype.card ρ := by
        have hrn := Hsub.mulVecLin.finrank_range_add_finrank_ker
        rw [Matrix.finrank_range_mulVecLin, LinearMap.ker_eq_bot.mpr hlin, finrank_bot, add_zero,
          Module.finrank_fintype_fun_eq_card, hcard_col] at hrn
        exact hrn
      have hle_rk : Hsub.rank ≤ H.rank :=
        H.rank_submatrix_le id (fun p : Fset × α ↦ (p.1.val, p.2))
      omega
    have hrank_eq : H.rank = Fintype.card ρ := le_antisymm H.rank_le_card_height hsub_rk
    refine ⟨hk, ?_, fun Fset hF c hc hc0 ↦ ?_⟩
    · rw [finrank_arrayCheckedBy, hrank_eq, hρ]
      have hmul : (Fintype.card ν - k) * Fintype.card α =
          Fintype.card ν * Fintype.card α - k * Fintype.card α := Nat.sub_mul _ _ _
      have hle : k * Fintype.card α ≤ Fintype.card ν * Fintype.card α :=
        Nat.mul_le_mul_right _ hk
      omega
    · let Ffin : Finset ν := Fset.toFinset
      have hFfin : Ffin.card = Fintype.card ν - k := by
        simpa [Ffin, Set.ncard_eq_toFinset_card'] using hF
      have hc0' : ∀ i ∉ Ffin, c i = 0 := fun i hi ↦ hc0 i (by simpa [Ffin] using hi)
      let Hsub : Matrix ρ (Ffin × α) F := H.submatrix id (fun p : Ffin × α ↦ (p.1.val, p.2))
      let x : Ffin × α → F := fun p ↦ c p.1.val p.2
      have hx0 : Hsub.mulVecLin x = 0 := by
        rw [Matrix.mulVecLin_apply, ← mulVec_arrayFlatten_eq_submatrix_mulVec H Ffin c hc0']
        exact mem_arrayCheckedBy_iff.mp hc
      have hx_eq : x = 0 := (hinj Ffin hFfin) (hx0.trans (LinearMap.map_zero _).symm)
      ext i a
      by_cases hi : i ∈ Ffin
      · exact congrFun hx_eq (⟨i, hi⟩, a)
      · exact congrFun (hc0' i hi) a

/-- Node-level minimum Hamming distance of an `(n, k)` MDS array code with `1 ≤ k` and nonempty
subpacket alphabet `α` equals `Fintype.card ν - k + 1`. -/
theorem IsMDSArrayCode.hammingMinDist_eq [Fintype α] [Nonempty α] [DecidableEq F]
    {C : LinearArrayCode F ν α} {k : ℕ} (h : IsMDSArrayCode C k) (hk : 1 ≤ k) :
    (C : Set (ν → (α → F))).hammingMinDist = Fintype.card ν - k + 1 := by
  classical
  have hfin : Module.finrank F C = k * Fintype.card α := h.finrank_eq
  have hpos_dim : 0 < Module.finrank F C := by
    rw [hfin]
    exact Nat.mul_pos hk Fintype.card_pos
  have hC_ne : C ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hpos_dim
    omega
  have hnt : (C : Set (ν → (α → F))).Nontrivial := by
    obtain ⟨c, hcC, hc0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC_ne
    exact ⟨0, C.zero_mem, c, hcC, hc0.symm⟩
  apply le_antisymm
  · have hkuniv : k ≤ (Set.univ : Set ν).ncard := by
      simpa [Set.ncard_univ, Nat.card_eq_fintype_card] using h.le_card
    obtain ⟨s, -, hs⟩ := Set.exists_subset_card_eq hkuniv
    have hs_ne : s.Nonempty := Set.ncard_pos (Set.toFinite s) |>.mp (by omega)
    obtain ⟨i₀, hi₀⟩ := hs_ne
    obtain ⟨a₀⟩ := ‹Nonempty α›
    let v : s → (α → F) := Pi.single ⟨i₀, hi₀⟩ (Pi.single a₀ (1 : F))
    let c := (h.equiv hs).symm v
    have hc_ne : c.val ≠ 0 := by
      intro h0
      have hi : c.val i₀ a₀ = 1 := by
        have hv := h.equiv_symm_apply hs v ⟨i₀, hi₀⟩
        have hva := congrFun hv a₀
        simpa [v] using hva
      rw [h0, Pi.zero_apply, Pi.zero_apply] at hi
      exact zero_ne_one hi
    have hsupp : Function.support c.val ⊆ insert i₀ sᶜ := by
      intro i hi
      by_cases his : i ∈ s
      · by_cases hii₀ : i = i₀
        · exact Or.inl hii₀
        · exfalso
          have hne : (⟨i, his⟩ : s) ≠ ⟨i₀, hi₀⟩ := fun hsub ↦ hii₀ (congrArg Subtype.val hsub)
          have hci : c.val i = 0 := by
            have hv := h.equiv_symm_apply hs v ⟨i, his⟩
            simpa [c, v, Pi.single_eq_of_ne hne] using hv
          exact hi hci
      · exact Or.inr his
    have hwt : hammingNorm c.val ≤ 1 + sᶜ.ncard := by
      rw [hammingNorm_eq_ncard_support]
      exact (Set.ncard_le_ncard hsupp).trans ((Set.ncard_insert_le _ _).trans (by omega))
    have hsum := Set.ncard_add_ncard_compl s
    rw [Nat.card_eq_fintype_card, hs] at hsum
    have hd := Set.hammingMinDist_le_hammingNorm C.zero_mem c.property hc_ne
    omega
  · rw [Set.le_hammingMinDist_iff hnt]
    intro x hx y hy hxy
    have hdiff : x - y ∈ C := C.sub_mem hx hy
    have hdiff_ne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    rw [hammingDist_eq_hammingNorm_sub, hammingNorm_eq_ncard_support]
    by_contra hlt
    have hle : (Function.support (x - y)).ncard ≤ Fintype.card ν - k := by omega
    exact hdiff_ne (h.eq_zero_of_forall_notMem_eq_zero hle hdiff fun i hi ↦
      Function.notMem_support.mp hi)

/-- Simultaneous relabeling of nodes and subpacket coordinates preserves `IsMDSArrayCode`. -/
theorem isMDSArrayCode_map_arrayEquiv {κ β : Type*} [Fintype κ]
    (C : LinearArrayCode F ν α) (eν : κ ≃ ν) (eα : β ≃ α) (k : ℕ) :
    IsMDSArrayCode (C.map (arrayEquiv F eν eα).toLinearMap) k ↔ IsMDSArrayCode C k := by
  have hcard : Fintype.card κ = Fintype.card ν := Fintype.card_congr eν
  constructor
  · rintro ⟨hk, hbij⟩
    refine ⟨hcard ▸ hk, fun s hs ↦ ?_⟩
    let s' : Set κ := eν ⁻¹' s
    have hs' : s'.ncard = k := by
      have himg : eν '' s' = s := eν.image_preimage s
      rw [← hs, ← himg, Set.ncard_image_of_injective _ eν.injective]
    have hb := hbij s' hs'
    let eS : s' ≃ s := eν.subtypeEquiv fun _ ↦ Iff.rfl
    let φ : (s' → (β → F)) ≃ (s → (α → F)) :=
      { toFun := fun f i a ↦ f (eS.symm i) (eα.symm a)
        invFun := fun g j b ↦ g (eS j) (eα b)
        left_inv := fun f ↦ by ext j b; simp
        right_inv := fun g ↦ by ext i a; simp }
    have hcomp :
        (fun c : C ↦ fun i : s ↦ c.val i) =
          φ ∘ (fun y : C.map (arrayEquiv F eν eα).toLinearMap ↦ fun j : s' ↦ y.val j) ∘
            fun c : C ↦ ⟨arrayEquiv F eν eα c.val, Submodule.mem_map_of_mem c.property⟩ := by
      ext c i a
      simp [φ, eS]
    rw [hcomp]
    refine φ.bijective.comp (hb.comp ?_)
    exact
      ⟨fun _ _ h ↦ Subtype.ext ((arrayEquiv F eν eα).injective (congrArg Subtype.val h)),
       fun y ↦ by
         rcases y.property with ⟨c, hc, hcy⟩
         exact ⟨⟨c, hc⟩, Subtype.ext hcy⟩⟩
  · rintro ⟨hk, hbij⟩
    refine ⟨hcard.symm ▸ hk, fun s' hs' ↦ ?_⟩
    let s : Set ν := eν '' s'
    have hs : s.ncard = k := by rw [Set.ncard_image_of_injective _ eν.injective, hs']
    have hb := hbij s hs
    let eS : s' ≃ s := eν.subtypeEquiv fun _ ↦
      ⟨fun hj ↦ Set.mem_image_of_mem eν hj, fun ⟨_, hj', heq⟩ ↦ eν.injective heq ▸ hj'⟩
    let φ : (s → (α → F)) ≃ (s' → (β → F)) :=
      { toFun := fun g j b ↦ g (eS j) (eα b)
        invFun := fun f i a ↦ f (eS.symm i) (eα.symm a)
        left_inv := fun g ↦ by ext i a; simp
        right_inv := fun f ↦ by ext j b; simp }
    have hcomp :
        (fun y : C.map (arrayEquiv F eν eα).toLinearMap ↦ fun j : s' ↦ y.val j) =
          φ ∘ (fun c : C ↦ fun i : s ↦ c.val i) ∘
            fun y : C.map (arrayEquiv F eν eα).toLinearMap ↦
              ⟨(arrayEquiv F eν eα).symm y.val, (Submodule.mem_map_equiv C).mp y.property⟩ := by
      ext y j b
      simp [φ, eS]
    rw [hcomp]
    refine φ.bijective.comp (hb.comp ?_)
    exact
      ⟨fun _ _ h ↦ Subtype.ext ((arrayEquiv F eν eα).symm.injective (congrArg Subtype.val h)),
       fun c ↦ ⟨⟨arrayEquiv F eν eα c.val, Submodule.mem_map_of_mem c.property⟩,
         Subtype.ext ((arrayEquiv F eν eα).symm_apply_apply _)⟩⟩

/-- When the subpacket alphabet has size `1`, `(n, k)` MDS array codes of dimension `k ≥ 1`
coincide with classical scalar `IsMDS` linear codes via `arrayScalarEquiv`. -/
theorem isMDSArrayCode_iff_isMDS_of_unique [Unique α] [DecidableEq F]
    {C : LinearArrayCode F ν α} {k : ℕ} (hk : 1 ≤ k) (hfin : Module.finrank F C = k) :
    IsMDSArrayCode C k ↔ IsMDS (C.map (arrayScalarEquiv F ν α).toLinearMap) := by
  let D : LinearCode F ν := C.map (arrayScalarEquiv F ν α).toLinearMap
  have hfinD : Module.finrank F D = k := by
    simpa [D, LinearEquiv.finrank_map_eq] using hfin
  have hposD : 0 < Module.finrank F D := hfinD ▸ hk
  have hD_ne : D ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hposD
    omega
  have hle : k ≤ Fintype.card ν := by
    rw [← hfinD, ← Module.finrank_fintype_fun_eq_card (R := F) (η := ν)]
    exact Submodule.finrank_le D
  rw [isMDS_iff_forall_isInformationSet hD_ne, hfinD, isMDSArrayCode_def, and_iff_right hle]
  refine forall_congr' fun s ↦ imp_congr_right fun _ ↦ ?_
  rw [isInformationSet_def]
  let φ : (s → (α → F)) ≃ (s → F) :=
    { toFun := fun f i ↦ f i default
      invFun := fun g i _ ↦ g i
      left_inv := fun f ↦ by ext i a; rw [Subsingleton.elim a default]
      right_inv := fun _ ↦ rfl }
  let ψ : C ≃ D :=
    { toFun := fun c ↦ ⟨arrayScalarEquiv F ν α c.val, Submodule.mem_map_of_mem c.property⟩
      invFun := fun d ↦ ⟨(arrayScalarEquiv F ν α).symm d.val,
          (Submodule.mem_map_equiv C).mp d.property⟩
      left_inv := fun c ↦ Subtype.ext ((arrayScalarEquiv F ν α).symm_apply_apply _)
      right_inv := fun d ↦ Subtype.ext ((arrayScalarEquiv F ν α).apply_symm_apply _) }
  have hcomp :
      (fun c : C ↦ fun i : s ↦ c.val i) =
        φ.symm ∘ (fun d : D ↦ fun i : s ↦ d.val i) ∘ ψ := by
    ext c i a
    simp [φ, ψ, Subsingleton.elim a default]
  rw [hcomp]
  constructor
  · intro hb
    have hb1 : Function.Bijective (fun d : D ↦ fun i : s ↦ d.val i) := by
      have : (fun d : D ↦ fun i : s ↦ d.val i) =
          φ ∘ (fun c : C ↦ fun i : s ↦ c.val i) ∘ ψ.symm := by
        ext d i
        simp [φ, ψ]
      rw [this]
      exact φ.bijective.comp (hb.comp ψ.symm.bijective)
    exact hb1
  · intro hb
    exact φ.symm.bijective.comp (hb.comp ψ.bijective)

/-- Node shortening preserves the MDS array property when `k = k' + t` where `t = Sᶜ.ncard` is
the number of removed nodes. -/
theorem IsMDSArrayCode.arrayShorten {C : LinearArrayCode F ν α} {k : ℕ}
    (h : IsMDSArrayCode C k) {S : Set ν} [Fintype S] {k' : ℕ} (hk : k' + Sᶜ.ncard = k) :
    IsMDSArrayCode (arrayShorten C S) k' := by
  classical
  have hS_le : k' ≤ Fintype.card S := by
    have hsum := Set.ncard_add_ncard_compl S
    have hle := h.le_card
    rw [Nat.card_eq_fintype_card] at hsum
    rw [Set.fintypeCard_eq_ncard]
    omega
  refine ⟨hS_le, fun U hU ↦ ?_⟩
  let V : Set ν := (Subtype.val '' U) ∪ Sᶜ
  have hdisj : Disjoint (Subtype.val '' U) Sᶜ :=
    Set.disjoint_left.mpr fun _ ⟨x, _, hx⟩ hnx ↦ hnx (hx ▸ x.property)
  have hUimg : (Subtype.val '' U).ncard = k' := by
    rwa [Set.ncard_image_of_injective _ Subtype.val_injective]
  have hV : V.ncard = k := by
    rw [Set.ncard_union_eq hdisj, hUimg, hk]
  constructor
  · rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩ heq
    obtain ⟨c₁, hc₁, hc₁0, hcy₁⟩ := mem_arrayShorten.mp hy₁
    obtain ⟨c₂, hc₂, hc₂0, hcy₂⟩ := mem_arrayShorten.mp hy₂
    have hc_eq : (⟨c₁, hc₁⟩ : C) = ⟨c₂, hc₂⟩ := (h.bijective_restrict hV).1 <| by
      ext v a
      rcases v.property with ⟨x, hxU, hxv⟩ | hvS
      · have hy := congrFun (congrFun heq ⟨x, hxU⟩) a
        change y₁ x a = y₂ x a at hy
        have h1 := congrFun (hcy₁ x) a
        have h2 := congrFun (hcy₂ x) a
        change c₁ v.val a = c₂ v.val a
        rw [← hxv, h1, h2, hy]
      · change c₁ v.val a = c₂ v.val a
        rw [congrFun (hc₁0 v.val hvS) a, congrFun (hc₂0 v.val hvS) a]
    refine Subtype.ext (funext fun x ↦ ?_)
    have hc_val : c₁ = c₂ := congrArg Subtype.val hc_eq
    change y₁ x = y₂ x
    rw [← hcy₁ x, ← hcy₂ x, hc_val]
  · intro w
    let v : V → (α → F) := fun x ↦
      if hxS : x.val ∈ S then
        if hxU : (⟨x.val, hxS⟩ : S) ∈ U then w ⟨⟨x.val, hxS⟩, hxU⟩ else 0
      else 0
    obtain ⟨⟨c, hc⟩, hcv⟩ := (h.bijective_restrict hV).2 v
    have hc0 : ∀ i ∉ S, c i = 0 := by
      intro i hiS
      have hiV : i ∈ V := Or.inr hiS
      have hci := congrFun hcv ⟨i, hiV⟩
      simpa [v, hiS] using hci
    let y : S → (α → F) := fun j ↦ c j.val
    refine ⟨⟨y, mem_arrayShorten.mpr ⟨c, hc, hc0, fun _ ↦ rfl⟩⟩, ?_⟩
    ext x a
    have hxV : x.val.val ∈ V := Or.inl ⟨x.val, x.property, rfl⟩
    have hcx := congrFun (congrFun hcv ⟨x.val.val, hxV⟩) a
    simpa [y, v, x.val.property, x.property] using hcx

end MDSArrayCodes

/-! ### Exact repair, the cut-set bound, and MSR codes -/

section ExactRepairAndCutSet

private lemma card_mul_le_mul_sum_of_powersetCard_le {ι : Type*}
    {D : Finset ι} {d m ℓ : ℕ} (hD : D.card = d) (hm : 1 ≤ m) (hmd : m ≤ d)
    (f : ι → ℕ) (hbound : ∀ T ∈ D.powersetCard m, ℓ ≤ ∑ i ∈ T, f i) :
    d * ℓ ≤ m * ∑ i ∈ D, f i := by
  classical
  have hsum_all : (D.powersetCard m).card * ℓ ≤ ∑ T ∈ D.powersetCard m, ∑ i ∈ T, f i := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun T hT ↦ hbound T hT
  have hswap :
      ∑ T ∈ D.powersetCard m, ∑ i ∈ T, f i =
        ∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * f i := by
    calc
      ∑ T ∈ D.powersetCard m, ∑ i ∈ T, f i
          = ∑ T ∈ D.powersetCard m, ∑ i ∈ D, (if i ∈ T then f i else 0) := by
            refine Finset.sum_congr rfl fun T hT ↦ ?_
            have hTsub : T ⊆ D := (Finset.mem_powersetCard.mp hT).1
            exact (Finset.sum_congr rfl fun i hiT ↦ by simp [hiT]).trans
              (Finset.sum_subset hTsub fun i _ hiT ↦ by simp [hiT])
      _ = ∑ i ∈ D, ∑ T ∈ D.powersetCard m, (if i ∈ T then f i else 0) := Finset.sum_comm
      _ = ∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * f i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hcount :
      ∀ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card = (d - 1).choose (m - 1) := by
    intro i hiD
    have hbij :
        ((D.powersetCard m).filter fun T ↦ i ∈ T).card =
          ((D.erase i).powersetCard (m - 1)).card := by
      refine Finset.card_bij (fun T _ ↦ T.erase i) ?_ ?_ ?_
      · intro T hT
        rcases Finset.mem_filter.mp hT with ⟨hTm, hiT⟩
        rcases Finset.mem_powersetCard.mp hTm with ⟨hTD, hTcard⟩
        rw [Finset.mem_powersetCard]
        refine ⟨Finset.erase_subset_erase i hTD, ?_⟩
        rw [Finset.card_erase_of_mem hiT, hTcard]
      · intro T₁ hT₁ T₂ hT₂ heq
        rw [← Finset.insert_erase (Finset.mem_filter.mp hT₁).2,
          ← Finset.insert_erase (Finset.mem_filter.mp hT₂).2, heq]
      · intro U hU
        rcases Finset.mem_powersetCard.mp hU with ⟨hUsub, hUcard⟩
        have hiU : i ∉ U := fun hi ↦ Finset.notMem_erase i D (hUsub hi)
        refine ⟨insert i U, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
          ⟨Finset.insert_subset_iff.mpr ⟨hiD, hUsub.trans (Finset.erase_subset i D)⟩,
            by rw [Finset.card_insert_of_notMem hiU, hUcard]; omega⟩,
          Finset.mem_insert_self i U⟩, Finset.erase_insert hiU⟩
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hiD, hD]
  rw [hswap] at hsum_all
  have hrhs :
      (∑ i ∈ D, ((D.powersetCard m).filter fun T ↦ i ∈ T).card * f i) =
        (d - 1).choose (m - 1) * ∑ i ∈ D, f i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [hcount i hi]
  rw [hrhs, Finset.card_powersetCard, hD] at hsum_all
  have hchoose_mul : m * d.choose m = d * (d - 1).choose (m - 1) := by
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    simpa [mul_comm] using (Nat.add_one_mul_choose_eq d' m').symm
  have hmul : m * (d.choose m * ℓ) ≤ m * ((d - 1).choose (m - 1) * ∑ i ∈ D, f i) :=
    Nat.mul_le_mul_left m hsum_all
  have hmul2 : (d - 1).choose (m - 1) * (d * ℓ) ≤ (d - 1).choose (m - 1) * (m * ∑ i ∈ D, f i) := by
    calc
      (d - 1).choose (m - 1) * (d * ℓ) = (d * (d - 1).choose (m - 1)) * ℓ := by ring
      _ = (m * d.choose m) * ℓ := by rw [hchoose_mul]
      _ = m * (d.choose m * ℓ) := by ring
      _ ≤ m * ((d - 1).choose (m - 1) * ∑ i ∈ D, f i) := hmul
      _ = (d - 1).choose (m - 1) * (m * ∑ i ∈ D, f i) := by ring
  exact Nat.le_of_mul_le_mul_left hmul2 (Nat.choose_pos (by omega))

/-- An exact-repair procedure for failed node `j` of `C ⊆ ν → (α → F)` from surviving helper
set `D` downloading `β i` symbols from each helper `i ∈ D` exists when `j ∉ D` and there
exist helper encoders `helper i : (α → F) → (Fin (β i) → F)` and a recovery map reconstructing
`c j` for all `c ∈ C`. -/
def HasExactRepair {F ν α : Type*} (C : Set (ν → (α → F)))
    (j : ν) (D : Set ν) (β : D → ℕ) : Prop :=
  j ∉ D ∧
    ∃ (helper : ∀ i : D, (α → F) → (Fin (β i) → F))
      (recover : (∀ i : D, Fin (β i) → F) → (α → F)),
      ∀ c ∈ C, recover (fun i ↦ helper i (c i.val)) = c j

/-- Defining formula for `HasExactRepair`. -/
theorem hasExactRepair_def {F ν α : Type*} (C : Set (ν → (α → F)))
    (j : ν) (D : Set ν) (β : D → ℕ) :
    HasExactRepair C j D β ↔
      j ∉ D ∧
        ∃ (helper : ∀ i : D, (α → F) → (Fin (β i) → F))
          (recover : (∀ i : D, Fin (β i) → F) → (α → F)),
          ∀ c ∈ C, recover (fun i ↦ helper i (c i.val)) = c j :=
  Iff.rfl

/-- A linear exact-repair procedure for failed node `j` of a linear array code `C` from helper
set `D` downloading `β i` linear symbols from helper `i ∈ D`. -/
def HasLinearRepair {F ν α : Type*} [Semiring F] (C : LinearArrayCode F ν α)
    (j : ν) (D : Set ν) (β : D → ℕ) : Prop :=
  j ∉ D ∧
    ∃ (helper : ∀ i : D, (α → F) →ₗ[F] (Fin (β i) → F))
      (recover : (∀ i : D, Fin (β i) → F) →ₗ[F] (α → F)),
      ∀ c ∈ C, recover (fun i ↦ helper i (c i.val)) = c j

/-- Defining formula for `HasLinearRepair`. -/
theorem hasLinearRepair_def {F ν α : Type*} [Semiring F] (C : LinearArrayCode F ν α)
    (j : ν) (D : Set ν) (β : D → ℕ) :
    HasLinearRepair C j D β ↔
      j ∉ D ∧
        ∃ (helper : ∀ i : D, (α → F) →ₗ[F] (Fin (β i) → F))
          (recover : (∀ i : D, Fin (β i) → F) →ₗ[F] (α → F)),
          ∀ c ∈ C, recover (fun i ↦ helper i (c i.val)) = c j :=
  Iff.rfl

/-- Every linear exact-repair procedure induces an exact-repair procedure on the underlying
set of codewords. -/
theorem HasLinearRepair.hasExactRepair {F ν α : Type*} [Semiring F]
    {C : LinearArrayCode F ν α} {j : ν} {D : Set ν} {β : D → ℕ}
    (h : HasLinearRepair C j D β) :
    HasExactRepair (C : Set (ν → (α → F))) j D β := by
  obtain ⟨hjD, helper, recover, hrec⟩ := h
  exact ⟨hjD, fun i ↦ helper i, recover, fun c hc ↦ hrec c hc⟩

private lemma helper_cast_eq {F ι V : Type*} {β : ι → ℕ}
    (h : ∀ i : ι, V → (Fin (β i) → F)) {i₁ i₂ : ι} (hi : i₁ = i₂)
    {v₁ v₂ : V} (hv : v₁ = v₂) {n : ℕ} (hn : n = β i₁) :
    (fun k : Fin n ↦ h i₁ v₁ (Fin.cast hn k)) =
      (fun k : Fin n ↦ h i₂ v₂ (Fin.cast (hn.trans (congrArg β hi)) k)) := by
  subst hi
  subst hv
  rfl

private lemma helper_cast_eq_right {F ι V : Type*} {β : ι → ℕ}
    (h : ∀ i : ι, V → (Fin (β i) → F)) {i₁ i₂ : ι} (hi : i₁ = i₂)
    {v₁ v₂ : V} (hv : v₁ = v₂) (hβ : β i₁ = β i₂) :
    (fun k : Fin (β i₂) ↦ h i₁ v₁ (Fin.cast hβ.symm k)) = h i₂ v₂ := by
  subst hi
  subst hv
  rfl

private lemma hasLinearRepair_congr {F ν α : Type*} [Semiring F] {C : LinearArrayCode F ν α}
    {j₁ j₂ : ν} (hj : j₁ = j₂) {D₁ D₂ : Set ν} (hD : D₁ = D₂)
    {β₁ : D₁ → ℕ} {β₂ : D₂ → ℕ}
    (hβ : ∀ i (hi₁ : i ∈ D₁) (hi₂ : i ∈ D₂), β₁ ⟨i, hi₁⟩ = β₂ ⟨i, hi₂⟩) :
    HasLinearRepair C j₁ D₁ β₁ ↔ HasLinearRepair C j₂ D₂ β₂ := by
  subst hj
  subst hD
  have hbeq : β₁ = β₂ := funext fun i ↦ hβ i.val i.property i.property
  subst hbeq
  rfl

/-- Relabeling nodes and subpackets transports `HasLinearRepair` covariantly. -/
theorem hasLinearRepair_map_arrayEquiv {F ν κ α γ : Type*} [Semiring F]
    (C : LinearArrayCode F ν α) (eν : κ ≃ ν) (eα : γ ≃ α)
    (j : κ) (D : Set κ) (β : D → ℕ) :
    HasLinearRepair (C.map (arrayEquiv F eν eα).toLinearMap) j D β ↔
      HasLinearRepair C (eν j) (eν '' D)
        (fun i ↦ β ⟨eν.symm i.val, by
          obtain ⟨x, hx, hxi⟩ := i.property
          simpa [← hxi] using hx⟩) := by
  let eD : D ≃ ↥(eν '' D) :=
    { toFun := fun i ↦ ⟨eν i.val, Set.mem_image_of_mem eν i.property⟩
      invFun := fun i ↦ ⟨eν.symm i.val, by
        obtain ⟨x, hx, hxi⟩ := i.property
        simpa [← hxi] using hx⟩
      left_inv := fun i ↦ Subtype.ext (eν.symm_apply_apply i.val)
      right_inv := fun i ↦ Subtype.ext (eν.apply_symm_apply i.val) }
  let β' : ↥(eν '' D) → ℕ := fun i ↦ β (eD.symm i)
  change HasLinearRepair (C.map (arrayEquiv F eν eα).toLinearMap) j D β ↔
    HasLinearRepair C (eν j) (eν '' D) β'
  have hβ_forw : ∀ i : D, β' (eD i) = β i := fun i ↦ congrArg β (eD.symm_apply_apply i)
  let eSub : (γ → F) ≃ₗ[F] (α → F) := LinearEquiv.funCongrLeft F F eα.symm
  constructor
  · rintro ⟨hjD, helper, recover, hrec⟩
    refine ⟨fun ⟨x, hx, hxj⟩ ↦ hjD (eν.injective hxj ▸ hx), ?_⟩
    let pull : (∀ j : ↥(eν '' D), Fin (β' j) → F) →ₗ[F] (∀ i : D, Fin (β i) → F) :=
      { toFun := fun f i k ↦ f (eD i) (Fin.cast (hβ_forw i).symm k)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨fun i ↦ (helper (eD.symm i)).comp eSub.symm.toLinearMap,
      eSub.toLinearMap.comp (recover.comp pull), fun c hc ↦ ?_⟩
    have hc' := hrec (arrayEquiv F eν eα c) (Submodule.mem_map_of_mem hc)
    have hcomp :
        pull (fun i : ↥(eν '' D) ↦ helper (eD.symm i) (eSub.symm (c i.val))) =
          fun i : D ↦ helper i (arrayEquiv F eν eα c i.val) := by
      ext1 i
      exact helper_cast_eq_right (fun i v ↦ helper i v) (eD.symm_apply_apply i) rfl (hβ_forw i)
    ext a
    have hfa := congrFun hc' (eα.symm a)
    change (recover (pull fun i ↦ helper (eD.symm i) (eSub.symm (c i.val)))) (eα.symm a) =
        c (eν j) a
    rw [hcomp, hfa]
    simp [arrayEquiv_apply]
  · rintro ⟨hjD, helper, recover, hrec⟩
    refine ⟨fun hmem ↦ hjD (Set.mem_image_of_mem eν hmem), ?_⟩
    let helper' : ∀ i : D, (γ → F) →ₗ[F] (Fin (β i) → F) := fun i ↦
      { toFun := fun v k ↦ helper (eD i) (eSub v) (Fin.cast (hβ_forw i).symm k)
        map_add' := fun v w ↦ by ext k; simp [map_add]
        map_smul' := fun r v ↦ by ext k; simp [map_smul] }
    let pull' : (∀ i : D, Fin (β i) → F) →ₗ[F] (∀ i : ↥(eν '' D), Fin (β' i) → F) :=
      { toFun := fun f i ↦ f (eD.symm i)
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    refine ⟨helper', eSub.symm.toLinearMap.comp (recover.comp pull'), fun y hy ↦ ?_⟩
    obtain ⟨c, hc, rfl⟩ := Submodule.mem_map.mp hy
    have hc' := hrec c hc
    have hcomp :
        pull' (fun i : D ↦ helper' i (arrayEquiv F eν eα c i.val)) =
          fun i : ↥(eν '' D) ↦ helper i (c i.val) := by
      ext1 i
      have hv : eSub (arrayEquiv F eν eα c (eD.symm i).val) = c i.val := by
        ext a
        change c (eν (eν.symm i.val)) (eα (eα.symm a)) = c i.val a
        simp
      have heq := helper_cast_eq (fun i v ↦ helper i v) (eD.apply_symm_apply i) hv
        (hβ_forw (eD.symm i)).symm
      simpa [pull', helper', Fin.cast_cast, Fin.cast_refl] using heq
    ext b
    have hfa := congrFun hc' (eα b)
    change (recover (pull' fun i ↦ helper' i (arrayEquiv F eν eα c i.val))) (eα b) =
      c (eν j) (eα b)
    rw [hcomp, hfa]

private lemma sum_sub_eq_sum_toFinset {ν : Type*} (D : Set ν) [Fintype D]
    [DecidablePred (· ∈ D)] (β : D → ℕ) :
    ∑ i : D, β i = ∑ i ∈ D.toFinset, (fun x ↦ if hx : x ∈ D then β ⟨x, hx⟩ else 0) i :=
  Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ Set.mem_toFinset.mpr i.property)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, Set.mem_toFinset.mp hx⟩, Finset.mem_univ _, rfl⟩)
    fun i _ ↦ by
      by_cases h : i.val ∈ D
      · simp [h]
      · exact absurd i.property h

private lemma sum_finset_subtype_eq {ν : Type*} (D : Set ν) [DecidablePred (· ∈ D)]
    (β : D → ℕ) (T : Finset ν) (hSD : (T : Set ν) ⊆ D) :
    ∑ i : T, β ⟨i.val, hSD i.property⟩ =
        ∑ i ∈ T, (fun x ↦ if hx : x ∈ D then β ⟨x, hx⟩ else 0) i := by
  refine Finset.sum_bij (fun i _ ↦ i.val) (fun i _ ↦ i.property) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun x hx ↦ ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩) fun i _ ↦ ?_
  split_ifs with h
  · rfl
  · exact absurd (hSD i.property) h

private lemma cutSet_sdiff_insert_ncard {ν : Type*} [Finite ν] {j : ν} {D : Set ν}
    (hjD : j ∉ D) {T : Finset ν} (hTD : (T : Set ν) ⊆ D) {d k m : ℕ}
    (hD : D.ncard = d) (hT : T.card = m) (hm : m = d - k + 1) (hkd : k ≤ d) :
    (insert j (D \ (T : Set ν))).ncard = k := by
  have hdisj : Disjoint (D \ (T : Set ν)) (T : Set ν) := disjoint_sdiff_self_left
  have hsum := Set.ncard_union_eq hdisj
  rw [Set.sdiff_union_of_subset hTD, hD, Set.ncard_coe_finset, hT] at hsum
  have hjnot : j ∉ D \ (T : Set ν) := fun hj ↦ hjD hj.1
  rw [Set.ncard_insert_of_notMem hjnot]
  omega

/-- **Cut-set bound (linear exact repair over an arbitrary field)**: for any `(n, k)` MDS
array code `C` with `1 ≤ k`, failed node `j ∉ D`, and `d = D.ncard ≥ k`, any linear exact-repair
procedure downloading `β i` symbols from helper `i ∈ D` satisfies
`d * Fintype.card α ≤ (d - k + 1) * ∑ i : D, β i`. -/
theorem IsMDSArrayCode.linear_cutSet_bound {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {k d : ℕ} (h : IsMDSArrayCode C k) (hk : 1 ≤ k)
    {j : ν} {D : Set ν} [Fintype D] (hD : D.ncard = d) (hkd : k ≤ d) {β : D → ℕ}
    (hrep : HasLinearRepair C j D β) :
    d * Fintype.card α ≤ (d - k + 1) * ∑ i : D, β i := by
  classical
  obtain ⟨hjD, helper, recover, hrec⟩ := hrep
  let β_ext : ν → ℕ := fun i ↦ if hi : i ∈ D then β ⟨i, hi⟩ else 0
  rw [sum_sub_eq_sum_toFinset]
  have hD_card : D.toFinset.card = d := by rwa [Set.ncard_eq_toFinset_card'] at hD
  refine card_mul_le_mul_sum_of_powersetCard_le hD_card (by omega) (by omega) β_ext ?_
  intro T hT
  rcases Finset.mem_powersetCard.mp hT with ⟨hTD, hTcard⟩
  have hSD : (T : Set ν) ⊆ D := fun i hi ↦ Set.mem_toFinset.mp (hTD hi)
  let S' : Set ν := insert j (D \ (T : Set ν))
  have hS'_card : S'.ncard = k := cutSet_sdiff_insert_ncard hjD hSD hD hTcard rfl hkd
  let putJ : (α → F) →ₗ[F] (S' → α → F) :=
    { toFun := fun v x ↦ if x.val = j then v else 0
      map_add' := fun v₁ v₂ ↦ by ext x; by_cases hxj : x.val = j <;> simp [hxj]
      map_smul' := fun r v ↦ by ext x; by_cases hxj : x.val = j <;> simp [hxj] }
  let extLin : (α → F) →ₗ[F] C := (h.equiv hS'_card).symm.toLinearMap.comp putJ
  let projT : (α → F) →ₗ[F] (∀ i : T, Fin (β ⟨i.val, hSD i.property⟩) → F) :=
    { toFun := fun v i ↦ helper ⟨i.val, hSD i.property⟩ ((extLin v).val i.val)
      map_add' := fun v₁ v₂ ↦ by ext i b; simp
      map_smul' := fun r v ↦ by ext i b; simp }
  have hproj_inj : Function.Injective projT := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hall : ∀ i : D, helper i ((extLin v).val i.val) = 0 := by
      intro i
      by_cases hiT : i.val ∈ T
      · exact funext fun b ↦ congrFun (congrFun hv ⟨i.val, hiT⟩) b
      · have hzero : (extLin v).val i.val = 0 := by
          have hve := h.equiv_symm_apply hS'_card (putJ v) ⟨i.val, Or.inr ⟨i.property, hiT⟩⟩
          have hne : i.val ≠ j := fun heq ↦ hjD (heq ▸ i.property)
          simpa [extLin, putJ, hne] using hve
        rw [hzero, map_zero]
    have hrec0 := hrec (extLin v).val (extLin v).property
    have hall_zero : (fun i : D ↦ helper i ((extLin v).val i.val)) = 0 := funext hall
    rw [hall_zero, map_zero] at hrec0
    have hj_val : (extLin v).val j = v := by
      simpa [extLin, putJ] using h.equiv_symm_apply hS'_card (putJ v) ⟨j, Set.mem_insert j _⟩
    rw [hj_val] at hrec0
    exact hrec0.symm
  have hdim := LinearMap.finrank_le_finrank_of_injective hproj_inj
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_pi_fintype] at hdim
  simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hdim
  exact hdim.trans_eq (sum_finset_subtype_eq D β T hSD)

/-- **Cut-set bound (general exact repair over a finite field)**: for any `(n, k)` MDS array
code `C` over a finite field `F` with `1 ≤ k`, failed node `j ∉ D`, and `d = D.ncard ≥ k`, any
(possibly nonlinear) exact-repair procedure downloading `β i` field symbols from helper `i ∈ D`
satisfies `d * Fintype.card α ≤ (d - k + 1) * ∑ i : D, β i`. -/
theorem IsMDSArrayCode.cutSet_bound {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k d : ℕ}
    (h : IsMDSArrayCode C k) (hk : 1 ≤ k) {j : ν} {D : Set ν} [Fintype D]
    (hD : D.ncard = d) (hkd : k ≤ d) {β : D → ℕ}
    (hrep : HasExactRepair (C : Set (ν → (α → F))) j D β) :
    d * Fintype.card α ≤ (d - k + 1) * ∑ i : D, β i := by
  classical
  obtain ⟨hjD, helper, recover, hrec⟩ := hrep
  let β_ext : ν → ℕ := fun i ↦ if hi : i ∈ D then β ⟨i, hi⟩ else 0
  rw [sum_sub_eq_sum_toFinset]
  have hD_card : D.toFinset.card = d := by rwa [Set.ncard_eq_toFinset_card'] at hD
  refine card_mul_le_mul_sum_of_powersetCard_le hD_card (by omega) (by omega) β_ext ?_
  intro T hT
  rcases Finset.mem_powersetCard.mp hT with ⟨hTD, hTcard⟩
  have hSD : (T : Set ν) ⊆ D := fun i hi ↦ Set.mem_toFinset.mp (hTD hi)
  let S' : Set ν := insert j (D \ (T : Set ν))
  have hS'_card : S'.ncard = k := cutSet_sdiff_insert_ncard hjD hSD hD hTcard rfl hkd
  let cOf : (α → F) → C := fun v ↦
    (h.equiv hS'_card).symm fun x ↦ if x.val = j then v else 0
  let φ : (α → F) → (∀ i : T, Fin (β ⟨i.val, hSD i.property⟩) → F) :=
    fun v i ↦ helper ⟨i.val, hSD i.property⟩ ((cOf v).val i.val)
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ hv
    have hall : ∀ i : D, helper i ((cOf v₁).val i.val) = helper i ((cOf v₂).val i.val) := by
      intro i
      by_cases hiT : i.val ∈ T
      · exact funext fun b ↦ congrFun (congrFun hv ⟨i.val, hiT⟩) b
      · have hiS' : i.val ∈ S' := Or.inr ⟨i.property, hiT⟩
        have hne : i.val ≠ j := fun heq ↦ hjD (heq ▸ i.property)
        have hc1 : (cOf v₁).val i.val = 0 := by
          simpa [cOf, hne] using h.equiv_symm_apply hS'_card
            (fun x : S' ↦ if x.val = j then v₁ else 0) ⟨i.val, hiS'⟩
        have hc2 : (cOf v₂).val i.val = 0 := by
          simpa [cOf, hne] using h.equiv_symm_apply hS'_card
            (fun x : S' ↦ if x.val = j then v₂ else 0) ⟨i.val, hiS'⟩
        rw [hc1, hc2]
    have h1 := hrec (cOf v₁).val (cOf v₁).property
    have h2 := hrec (cOf v₂).val (cOf v₂).property
    have hj1 : (cOf v₁).val j = v₁ := by
      simpa [cOf] using h.equiv_symm_apply hS'_card
        (fun x : S' ↦ if x.val = j then v₁ else 0) ⟨j, Set.mem_insert j _⟩
    have hj2 : (cOf v₂).val j = v₂ := by
      simpa [cOf] using h.equiv_symm_apply hS'_card
        (fun x : S' ↦ if x.val = j then v₂ else 0) ⟨j, Set.mem_insert j _⟩
    rw [funext hall] at h1
    rw [← hj1, ← hj2, ← h1, ← h2]
  have hcard := Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_fun, Nat.card_pi, Nat.card_eq_fintype_card (α := α)] at hcard
  simp only [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _), Fintype.card_fin,
    Finset.prod_pow_eq_pow_sum] at hcard
  have hle := (Nat.pow_le_pow_iff_right (Finite.one_lt_card (α := F))).mp hcard
  exact hle.trans_eq (sum_finset_subtype_eq D β T hSD)

/-- Rational form of the cut-set bound over a finite field:
`((d : ℚ) * Fintype.card α) / (d - k + 1) ≤ ∑ i : D, β i`. -/
theorem IsMDSArrayCode.rat_cutSet_bound {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k d : ℕ}
    (h : IsMDSArrayCode C k) (hk : 1 ≤ k) {j : ν} {D : Set ν} [Fintype D]
    (hD : D.ncard = d) (hkd : k ≤ d) {β : D → ℕ}
    (hrep : HasExactRepair (C : Set (ν → (α → F))) j D β) :
    ((d : ℚ) * (Fintype.card α : ℚ)) / ((d - k + 1 : ℕ) : ℚ) ≤ ∑ i : D, (β i : ℚ) := by
  have hnat := h.cutSet_bound hk hD hkd hrep
  have hpos : (0 : ℚ) < ((d - k + 1 : ℕ) : ℚ) := by exact_mod_cast (by omega : 0 < d - k + 1)
  rw [div_le_iff₀ hpos]
  exact_mod_cast hnat.trans_eq (Nat.mul_comm _ _)

/-- An `(n, k)` MDS array code `C` is a **Minimum Storage Regenerating (MSR)** code for
`d` helper nodes when `1 ≤ k ≤ d ≤ Fintype.card ν - 1`, `(d - k + 1) ∣ d * Fintype.card α`,
and every single failed node `j` can be linearly exactly repaired from any `d` helper nodes `D`
with total bandwidth `(d - k + 1) * ∑ᶠ i : D, β i = d * Fintype.card α`. -/
def IsMSRCode {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : LinearArrayCode F ν α) (k d : ℕ) : Prop :=
  IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧
    (d - k + 1) ∣ d * Fintype.card α ∧
      ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
        ∃ β : D → ℕ, HasLinearRepair C j D β ∧
          (d - k + 1) * (∑ᶠ i : D, β i) = d * Fintype.card α

/-- Defining conjunction for `IsMSRCode`. -/
theorem isMSRCode_def {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    (C : LinearArrayCode F ν α) (k d : ℕ) :
    IsMSRCode C k d ↔
      IsMDSArrayCode C k ∧ 1 ≤ k ∧ k ≤ d ∧ d + 1 ≤ Fintype.card ν ∧
        (d - k + 1) ∣ d * Fintype.card α ∧
          ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
            ∃ β : D → ℕ, HasLinearRepair C j D β ∧
              (d - k + 1) * (∑ᶠ i : D, β i) = d * Fintype.card α :=
  Iff.rfl

/-- An MSR code is in particular an `(n, k)` MDS array code. -/
theorem IsMSRCode.isMDSArrayCode {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {k d : ℕ} (h : IsMSRCode C k d) : IsMDSArrayCode C k := h.1

/-- An MSR code achieves the exact minimum repair bandwidth `d * Fintype.card α / (d - k + 1)`
among all (possibly nonlinear) exact-repair schemes over a finite field. -/
theorem IsMSRCode.optimal_of_hasExactRepair {F ν α : Type*} [Field F] [Finite F]
    [Fintype ν] [Fintype α] {C : LinearArrayCode F ν α} {k d : ℕ}
    (h : IsMSRCode C k d) {j : ν} {D : Set ν} [Fintype D] (hjD : j ∉ D) (hD : D.ncard = d)
    {β' : D → ℕ} (hrep' : HasExactRepair (C : Set (ν → (α → F))) j D β') :
    ∃ β : D → ℕ, HasLinearRepair C j D β ∧
      (∑ i : D, β i) = (d * Fintype.card α) / (d - k + 1) ∧
      (∑ i : D, β i) ≤ ∑ i : D, β' i := by
  rcases h with ⟨hmds, hk, hkd, -, -, hrep⟩
  obtain ⟨β, hlin, hbw⟩ := hrep j D hjD hD
  rw [finsum_eq_sum_of_fintype] at hbw
  have hcut := hmds.cutSet_bound hk hD hkd hrep'
  have hm_pos : 0 < d - k + 1 := by omega
  have hdiv : ∑ i : D, β i = (d * Fintype.card α) / (d - k + 1) := by
    rw [← hbw, Nat.mul_div_cancel_left _ hm_pos]
  exact ⟨β, hlin, hdiv, Nat.le_of_mul_le_mul_left (hbw ▸ hcut) hm_pos⟩

/-- Simultaneous node and subpacket coordinate relabeling preserves `IsMSRCode`. -/
theorem isMSRCode_map_arrayEquiv {F ν κ α γ : Type*} [Field F] [Fintype ν] [Fintype κ]
    [Fintype α] [Fintype γ] (C : LinearArrayCode F ν α) (eν : κ ≃ ν) (eα : γ ≃ α)
    (k d : ℕ) :
    IsMSRCode (C.map (arrayEquiv F eν eα).toLinearMap) k d ↔ IsMSRCode C k d := by
  have hcardν : Fintype.card κ = Fintype.card ν := Fintype.card_congr eν
  have hcardα : Fintype.card γ = Fintype.card α := Fintype.card_congr eα
  rw [isMSRCode_def, isMSRCode_def, isMDSArrayCode_map_arrayEquiv, hcardν, hcardα]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h j' D' hj' hD'
    let j : κ := eν.symm j'
    let D : Set κ := eν ⁻¹' D'
    have hjD : j ∉ D := fun hj ↦ hj' (by simpa [j, D] using hj)
    have hD : D.ncard = d := by
      have himg : eν '' D = D' := eν.image_preimage D'
      rw [← hD', ← himg, Set.ncard_image_of_injective _ eν.injective]
    obtain ⟨β, hlin, hbw⟩ := h j D hjD hD
    have hlin' := (hasLinearRepair_map_arrayEquiv C eν eα j D β).mp hlin
    let eD : D ≃ D' :=
      { toFun := fun x ↦ ⟨eν x.val, x.property⟩
        invFun := fun y ↦ ⟨eν.symm y.val, by simp [D]⟩
        left_inv := fun x ↦ Subtype.ext (eν.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eν.apply_symm_apply y.val) }
    let β' : D' → ℕ := fun i ↦ β (eD.symm i)
    have hbw' : ∑ᶠ i : D', β' i = ∑ᶠ i : D, β i := finsum_comp_equiv eD.symm
    have hlin'' : HasLinearRepair C j' D' β' :=
      (hasLinearRepair_congr (eν.apply_symm_apply j') (eν.image_preimage D')
        fun i _ _ ↦ rfl).mp hlin'
    exact ⟨β', hlin'', hbw'.symm ▸ hbw⟩
  · intro h j D hjD hD
    let j' : ν := eν j
    let D' : Set ν := eν '' D
    have hj' : j' ∉ D' := fun ⟨x, hx, hxj⟩ ↦ hjD (eν.injective hxj ▸ hx)
    have hD' : D'.ncard = d := by rw [Set.ncard_image_of_injective _ eν.injective, hD]
    obtain ⟨β', hlin', hbw'⟩ := h j' D' hj' hD'
    let eD : D ≃ D' :=
      { toFun := fun x ↦ ⟨eν x.val, Set.mem_image_of_mem eν x.property⟩
        invFun := fun y ↦ ⟨eν.symm y.val, by
          obtain ⟨x, hx, hxy⟩ := y.property
          simpa [← hxy] using hx⟩
        left_inv := fun x ↦ Subtype.ext (eν.symm_apply_apply x.val)
        right_inv := fun y ↦ Subtype.ext (eν.apply_symm_apply y.val) }
    let β : D → ℕ := fun i ↦ β' (eD i)
    have hlin_congr :
        HasLinearRepair C (eν j) (eν '' D)
          (fun i ↦ β ⟨eν.symm i.val, by
            obtain ⟨x, hx, hxi⟩ := i.property
            simpa [← hxi] using hx⟩) :=
      (hasLinearRepair_congr rfl rfl fun i hi₁ hi₂ ↦ by
        simp only [β, eD, Equiv.coe_fn_mk, Equiv.apply_symm_apply]).mp hlin'
    have hlin : HasLinearRepair (C.map (arrayEquiv F eν eα).toLinearMap) j D β :=
      (hasLinearRepair_map_arrayEquiv C eν eα j D β).mpr hlin_congr
    have hbw : ∑ᶠ i : D, β i = ∑ᶠ i : D', β' i := finsum_comp_equiv eD
    exact ⟨β, hlin, hbw.symm ▸ hbw'⟩

private lemma finsum_const_of_fintype {ι : Type*} [Fintype ι] (b : ℕ) :
    (∑ᶠ _ : ι, b) = Fintype.card ι * b := by
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Node shortening preserves MSR optimality for uniform per-helper download `b`: if `C` is
`(n, k)` MDS and repairs any node from any `d` helpers by downloading `b` symbols per helper with
`(d - k + 1) * b = Fintype.card α`, then shortening `C` to `S` gives an `(n', k')` MSR code for
`d'` helper nodes (where `t = Sᶜ.ncard`, `k = k' + t`, `d = d' + t`). -/
theorem IsMDSArrayCode.arrayShorten_isMSRCode_of_uniform
    {F ν α : Type*} [Field F] [Fintype ν] [Fintype α]
    {C : LinearArrayCode F ν α} {k d b : ℕ} (hmds : IsMDSArrayCode C k)
    (hb : (d - k + 1) * b = Fintype.card α)
    (hrep : ∀ (j : ν) (D : Set ν), j ∉ D → D.ncard = d →
      HasLinearRepair C j D (fun _ ↦ b))
    {S : Set ν} [Fintype S] {k' d' : ℕ} (hk' : 1 ≤ k') (hkd' : k' ≤ d')
    (hd'n : d' + 1 ≤ Fintype.card S) (hk_eq : k' + Sᶜ.ncard = k)
    (hd_eq : d' + Sᶜ.ncard = d) :
    IsMSRCode (TauCeti.arrayShorten C S) k' d' := by
  classical
  have hmds' : IsMDSArrayCode (TauCeti.arrayShorten C S) k' := hmds.arrayShorten hk_eq
  have hm_eq : d' - k' + 1 = d - k + 1 := by omega
  have hdiv : d' - k' + 1 ∣ d' * Fintype.card α := by
    rw [hm_eq, ← hb]
    exact ⟨d' * b, by ring⟩
  refine ⟨hmds', hk', hkd', hd'n, hdiv, fun j' D' hj'D' hD' ↦ ?_⟩
  let Dfull : Set ν := (Subtype.val '' D') ∪ Sᶜ
  have hjDfull : j'.val ∉ Dfull := by
    rintro (⟨x, hx, hxj⟩ | hnx)
    · exact hj'D' (Subtype.ext hxj ▸ hx)
    · exact hnx j'.property
  have hdisj : Disjoint (Subtype.val '' D') Sᶜ :=
    Set.disjoint_left.mpr fun _ ⟨x, _, hx⟩ hnx ↦ hnx (hx ▸ x.property)
  have hDfull_card : Dfull.ncard = d := by
    rw [Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Subtype.val_injective,
      hD', hd_eq]
  obtain ⟨-, helper, recover, hrec⟩ := hrep j'.val Dfull hjDfull hDfull_card
  let pad : (∀ i : D', Fin b → F) →ₗ[F] (∀ i : Dfull, Fin b → F) :=
    { toFun := fun f i ↦
        if hiS : i.val ∈ S then
          if hiD : (⟨i.val, hiS⟩ : S) ∈ D' then f ⟨⟨i.val, hiS⟩, hiD⟩ else 0
        else 0
      map_add' := fun f g ↦ by
        ext i x
        by_cases hiS : i.val ∈ S
        · by_cases hiD : (⟨i.val, hiS⟩ : S) ∈ D' <;> simp [hiS, hiD]
        · simp [hiS]
      map_smul' := fun r f ↦ by
        ext i x
        by_cases hiS : i.val ∈ S
        · by_cases hiD : (⟨i.val, hiS⟩ : S) ∈ D' <;> simp [hiS, hiD]
        · simp [hiS] }
  refine ⟨fun _ ↦ b, ⟨hj'D', fun i ↦ helper ⟨i.val.val, Or.inl ⟨i.val, i.property, rfl⟩⟩,
    recover.comp pad, fun y hy ↦ ?_⟩, ?_⟩
  · obtain ⟨c, hcC, hc0, hcy⟩ := mem_arrayShorten.mp hy
    have hc_rec := hrec c hcC
    have hmatch : pad (fun i : D' ↦ helper ⟨i.val.val, Or.inl ⟨i.val, i.property, rfl⟩⟩ (y i)) =
        fun i : Dfull ↦ helper i (c i.val) := by
      ext i m
      by_cases hiS : i.val ∈ S
      · have hiD : (⟨i.val, hiS⟩ : S) ∈ D' := by
          rcases i.property with ⟨x, hx, hxi⟩ | hni
          · have hx_eq : x = ⟨i.val, hiS⟩ := Subtype.ext hxi
            exact hx_eq ▸ hx
          · exact absurd hiS hni
        have hyeq := hcy ⟨i.val, hiS⟩
        simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, hiS, hiD, dite_true]
        rw [← hyeq]
      · simp only [pad, LinearMap.coe_mk, AddHom.coe_mk, hiS, dite_false]
        rw [hc0 i.val hiS, map_zero]
    change recover (pad fun i ↦ helper _ (y i)) = y j'
    rw [hmatch, hc_rec, ← hcy j']
  · rw [@finsum_const_of_fintype D' (Fintype.ofFinite D') b]
    have hcardD' : @Fintype.card D' (Fintype.ofFinite D') = d' := by
      rwa [@Set.fintypeCard_eq_ncard _ D' (Fintype.ofFinite D')]
    rw [hcardD', hm_eq]
    calc
      (d - k + 1) * (d' * b) = d' * ((d - k + 1) * b) := by ring
      _ = d' * Fintype.card α := by rw [hb]

end ExactRepairAndCutSet

/-! ### Concrete domain witnesses and non-tautology counterexamples -/

section Witnesses

/-- Positive intended-domain witness: over every field `F`, the `(3, 1)` repetition array code of
subpacketization `2` (`c 0 = c 1 = c 2`) is an MSR code for `d = 2` helper nodes, strictly proper
(`C ≠ ⊥` and `C ≠ ⊤`). -/
theorem exists_isMSRCode_fin_three_fin_two (F : Type*) [Field F] :
    ∃ C : LinearArrayCode F (Fin 3) (Fin 2), C ≠ ⊥ ∧ C ≠ ⊤ ∧ IsMSRCode C 1 2 := by
  let repMap : (Fin 2 → F) →ₗ[F] (Fin 3 → (Fin 2 → F)) :=
    { toFun := fun v _ ↦ v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let C : LinearArrayCode F (Fin 3) (Fin 2) := LinearMap.range repMap
  have hne_bot : C ≠ ⊥ := by
    intro h
    have hmem : (fun (_ : Fin 3) (_ : Fin 2) ↦ (1 : F)) ∈ C := ⟨fun _ ↦ 1, rfl⟩
    rw [h, Submodule.mem_bot] at hmem
    exact one_ne_zero (congrFun (congrFun hmem 0) 0)
  have hne_top : C ≠ ⊤ := by
    intro h
    have hx : (fun (i : Fin 3) (_ : Fin 2) ↦ if i = 0 then (1 : F) else 0) ∈ C :=
      h ▸ Submodule.mem_top
    obtain ⟨v, hv⟩ := hx
    exact one_ne_zero ((congrFun (congrFun hv 0) 0).symm.trans (congrFun (congrFun hv 1) 0))
  have hmds : IsMDSArrayCode C 1 := by
    refine ⟨by simp, fun s hs ↦ ?_⟩
    rw [Set.ncard_eq_one] at hs
    obtain ⟨i₀, rfl⟩ := hs
    refine ⟨?_, fun w ↦ ⟨⟨repMap (w ⟨i₀, rfl⟩), ⟨w ⟨i₀, rfl⟩, rfl⟩⟩, ?_⟩⟩
    · rintro ⟨_, v₁, rfl⟩ ⟨_, v₂, rfl⟩ heq
      obtain rfl : v₁ = v₂ := congrFun heq ⟨i₀, rfl⟩
      rfl
    · ext j a
      obtain rfl : j = ⟨i₀, rfl⟩ := Subsingleton.elim _ _
      rfl
  refine ⟨C, hne_bot, hne_top, hmds, le_rfl, by omega, by simp, ⟨2, by simp⟩,
    fun j D hjD hD ↦ ?_⟩
  classical
  have hcardD : @Fintype.card D (Fintype.ofFinite D) = 2 := by
    rwa [@Set.fintypeCard_eq_ncard _ D (Fintype.ofFinite D)]
  let e : D ≃ Fin 2 := @Fintype.equivFinOfCardEq D (Fintype.ofFinite D) 2 hcardD
  refine ⟨fun _ ↦ 1, ⟨hjD, fun i ↦ ?_, ?_, fun c hc ↦ ?_⟩, ?_⟩
  · exact { toFun := fun v _ ↦ v (e i), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  · exact
      { toFun := fun m a ↦ m (e.symm a) 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
  · rcases hc with ⟨v, rfl⟩
    ext a
    simp [repMap, e.apply_symm_apply]
  · rw [@finsum_const_of_fintype D (Fintype.ofFinite D) 1, hcardD]
    simp

/-- Non-tautology witness: over every field `F`, there exists a nonzero linear array code on
`Fin 3` nodes with subpacketization `2` that fails to be `(3, 2)` MDS. -/
theorem exists_ne_bot_not_isMDSArrayCode (F : Type*) [Field F] :
    ∃ C : LinearArrayCode F (Fin 3) (Fin 2), C ≠ ⊥ ∧ ¬ IsMDSArrayCode C 2 := by
  let x₀ : Fin 3 → (Fin 2 → F) := fun i _ ↦ if i = 0 then 1 else 0
  let C : LinearArrayCode F (Fin 3) (Fin 2) := Submodule.span F {x₀}
  refine ⟨C, ?_, fun h ↦ ?_⟩
  · intro hbot
    have hx : x₀ ∈ C := Submodule.subset_span (Set.mem_singleton x₀)
    rw [hbot, Submodule.mem_bot] at hx
    exact one_ne_zero (congrFun (congrFun hx 0) 0)
  · have hdim := h.finrank_eq
    have hle : Module.finrank F C ≤ 1 :=
      (finrank_span_le_ncard {x₀} (Set.finite_singleton x₀)).trans (by simp)
    rw [hdim, Fintype.card_fin] at hle
    omega

/-- Non-tautology witness: over every field `F`, there exists a `(4, 2)` MDS array code of
subpacketization `3` (`C ≠ ⊥` and `C ≠ ⊤`) that fails to be an MSR code for `d = 3` helper nodes
because `d - k + 1 = 2` fails to divide `d * 3 = 9`. -/
theorem exists_isMDSArrayCode_not_isMSRCode (F : Type*) [Field F] :
    ∃ C : LinearArrayCode F (Fin 4) (Fin 3),
      C ≠ ⊥ ∧ C ≠ ⊤ ∧ IsMDSArrayCode C 2 ∧ ¬ IsMSRCode C 2 3 := by
  classical
  let M : Matrix (Fin 3) (Fin 3) F := Matrix.of fun a b ↦
    if a = 0 then (if b = 2 then -1 else 0)
    else if a = 1 then (if b = 0 then 1 else 0)
    else (if b = 0 then 0 else 1)
  have hM_mul0 : ∀ (v : Fin 3 → F) (a : Fin 3),
      (M *ᵥ v) a = if a = 0 then -v 2 else if a = 1 then v 0 else v 1 + v 2 := fun v a ↦ by
    fin_cases a <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hM_inj : ∀ v : Fin 3 → F, M *ᵥ v = 0 → v = 0 := by
    intro v hv
    have hv2 : v 2 = 0 := neg_eq_zero.mp (by simpa [hM_mul0] using congrFun hv 0)
    have hv0 : v 0 = 0 := by simpa [hM_mul0] using congrFun hv 1
    have hv1 : v 1 = 0 := by simpa [hM_mul0, hv2] using congrFun hv 2
    ext a
    fin_cases a <;> simp [hv0, hv1, hv2]
  have hM_fix : ∀ v : Fin 3 → F, M *ᵥ v = v → v = 0 := by
    intro v hv
    have h0 : -v 2 = v 0 := by simpa [hM_mul0] using congrFun hv 0
    have h1 : v 0 = v 1 := by simpa [hM_mul0] using congrFun hv 1
    have hv1 : v 1 = 0 := by simpa [hM_mul0] using congrFun hv 2
    have hv0 : v 0 = 0 := h1.trans hv1
    have hv2 : v 2 = 0 := by simpa [hv0] using h0
    ext a
    fin_cases a <;> simp [hv0, hv1, hv2]
  let enc : (Fin 3 → F) × (Fin 3 → F) →ₗ[F] (Fin 4 → (Fin 3 → F)) :=
    { toFun := fun p i ↦
        if i = 0 then p.1 else if i = 1 then p.2
        else if i = 2 then p.1 + p.2 else p.1 + M *ᵥ p.2
      map_add' := fun p q ↦ by
        ext i a
        fin_cases i <;> simp [Matrix.mulVec_add, add_assoc, add_left_comm]
      map_smul' := fun r p ↦ by
        ext i a
        fin_cases i <;> simp [Matrix.mulVec_smul, mul_add] }
  have henc_inj : Function.Injective enc := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    exact Prod.ext (by simpa [enc] using congrFun hp 0) (by simpa [enc] using congrFun hp 1)
  let C : LinearArrayCode F (Fin 4) (Fin 3) := LinearMap.range enc
  have hfin : Module.finrank F C = 6 := by
    rw [LinearMap.finrank_range_of_inj henc_inj, Module.finrank_prod,
      Module.finrank_fintype_fun_eq_card]
    simp
  have hmds : IsMDSArrayCode C 2 := by
    rw [isMDSArrayCode_iff_finrank_and_erase_zero]
    refine ⟨by decide, by rw [hfin]; simp, fun Fset hF c hc hc0 ↦ ?_⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := hc
    have hcompl : Fsetᶜ.ncard = 2 := by
      have hsum := Set.ncard_add_ncard_compl Fset
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hsum
      simp only [Fintype.card_fin] at hF
      omega
    obtain ⟨i, hi, j, hj, hij⟩ := (Set.one_lt_ncard (Set.toFinite Fsetᶜ)).mp (by omega)
    have hpair : ∀ {p q : Fin 4}, p < q → enc (u, v) p = 0 → enc (u, v) q = 0 →
        u = 0 ∧ v = 0 := by
      intro p q hpq hp hq
      fin_cases p <;> fin_cases q <;> simp at hpq
      · exact ⟨by simpa [enc] using hp, by simpa [enc] using hq⟩
      · have hu : u = 0 := by simpa [enc] using hp
        exact ⟨hu, by simpa [enc, hu] using hq⟩
      · have hu : u = 0 := by simpa [enc] using hp
        exact ⟨hu, hM_inj v (by simpa [enc, hu] using hq)⟩
      · have hv : v = 0 := by simpa [enc] using hp
        exact ⟨by simpa [enc, hv] using hq, hv⟩
      · have hv : v = 0 := by simpa [enc] using hp
        exact ⟨by simpa [enc, hv] using hq, hv⟩
      · have h2 : u + v = 0 := by simpa [enc] using hp
        have hv : v = 0 := hM_fix v ((eq_neg_of_add_eq_zero_right (by simpa [enc] using hq)).trans
          (eq_neg_of_add_eq_zero_right h2).symm)
        exact ⟨by simpa [hv] using h2, hv⟩
    have huv : u = 0 ∧ v = 0 := by
      rcases lt_trichotomy i j with hijlt | rfl | hjilt
      · exact hpair hijlt (hc0 i hi) (hc0 j hj)
      · exact absurd rfl hij
      · exact hpair hjilt (hc0 j hj) (hc0 i hi)
    rw [huv.1, huv.2, Prod.mk_zero_zero, map_zero]
  have hne_bot : C ≠ ⊥ := fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega
  have hne_top : C ≠ ⊤ := fun htop ↦ by
    rw [htop, finrank_top, Module.finrank_pi_fintype] at hfin
    simp [Module.finrank_fintype_fun_eq_card] at hfin
  refine ⟨C, hne_bot, hne_top, hmds, fun hmsr ↦ ?_⟩
  rcases hmsr with ⟨-, -, -, -, ⟨b, hb⟩, -⟩
  norm_num at hb
  omega

end Witnesses

end TauCeti
