module

public import PaperLib.GroupTheory.Geometric.SubgroupSeparability


/-!
# Marshall Hall's Subgroup Separability Theorem for Free Groups

Building on the general theory of separable subgroups (`Subgroup.IsSeparable`), profinite group
topology (`Group.profiniteTopology`), and subgroup-separable groups (`Group.IsLERF`) in
`PaperLib.GroupTheory.Geometric.SubgroupSeparability`, this module proves **Marshall Hall's
Subgroup Separability Theorem (1949)**: every finitely generated subgroup of a free group on an
arbitrary generator alphabet is separable in finite quotients (equivalently, closed in the profinite
topology).

The proof extends partial generator translations on the finite set of left cosets visited by word
suffixes of a finite generating set and an outside element to full permutations of that finite
coset subset, producing a homomorphism into a finite symmetric group whose point stabilizer
contains the subgroup while excluding the outside element.

## Main declarations

- `Subgroup.IsSeparable.exists_perm_fin_hom_notMem_map`,
  `Subgroup.isSeparable_iff_exists_perm_fin_hom`,
  `Subgroup.isSeparable_iff_exists_finite_group_hom`: finite symmetric-group and small finite-group
  separation characterizations of `Subgroup.IsSeparable`.
- `Group.IsLERF.of_injective`: pullback of `Group.IsLERF` along injective group homomorphisms.
- `Equiv.Perm.exists_perm_subtype_extending`, `Equiv.Perm.inv_apply_eq_of_apply_eq`,
  `MulAction.exists_perm_subtype_smul_eq`, `MulAction.inv_perm_subtype_apply_eq_of_smul_eq`:
  completion of partial action bijections on finite subsets to full permutations.
- `FreeGroup.wordSuffixes`, `FreeGroup.coe_lift_mk_apply_eq_mk_coset`,
  `FreeGroup.lift_mk_apply_eq_of_mem`, `FreeGroup.lift_mk_apply_ne_of_notMem`: suffix lists of
  signed words in `FreeGroup α` and exact coset tracking under lifted permutations.
- `FreeGroup.isSeparable_of_fg`, `FreeGroup.instIsLERF`, `IsFreeGroup.instIsLERF`,
  `IsFreeGroup.isSeparable_of_fg`, `IsFreeGroup.isClosed_profiniteTopology_of_fg`,
  `IsFreeGroup.isLERF_of_injective`: Marshall Hall's theorem (1949) and subgroup separability of
  groups embedding into free groups.
- `FreeGroup.isSeparable_zpowers_of_zero`, `FreeGroup.isClosed_profiniteTopology_zpowers_of_zero`,
  `Subgroup.not_isSeparable_zpowers_multiplicative_rat_one`: concrete `[Nontrivial]` positive and
  negative witnesses comparing cyclic subgroups of `FreeGroup (Fin 2)` and `Multiplicative ℚ`.
-/

public section

universe u v

/-! ### Finite Symmetric-Group Separation and Injective Pullback of LERF -/

namespace Subgroup

section PermSeparation

variable {G : Type u} [Group G]

/-- Every element `g` outside a separable subgroup `H ≤ G` is separated from `H.map φ` by a
homomorphism `φ : G →* Equiv.Perm (Fin m)` into a finite symmetric group. -/
theorem IsSeparable.exists_perm_fin_hom_notMem_map {H : Subgroup G} (hH : H.IsSeparable) {g : G}
    (hg : g ∉ H) :
    ∃ (m : ℕ) (φ : G →* Equiv.Perm (Fin m)), φ g ∉ H.map φ := by
  obtain ⟨Q, hgrp, hfin, φ₁, -, hφ₁⟩ :=
    (isSeparable_iff_exists_finite_quotient H).mp hH g hg
  let _ : Group Q := hgrp
  have : Finite Q := hfin
  let e : Q ≃ Fin (Nat.card Q) := Finite.equivFin Q
  let cHom : Equiv.Perm Q →* Equiv.Perm (Fin (Nat.card Q)) :=
    { toFun := Equiv.permCongr e
      map_one' := by ext x; simp
      map_mul' := fun σ τ ↦ by ext x; simp }
  let θ : Q →* Equiv.Perm (Fin (Nat.card Q)) := cHom.comp (MulAction.toPermHom Q Q)
  have hθ_inj : Function.Injective θ := fun a b hab ↦ by
    have hperm : MulAction.toPerm a = MulAction.toPerm b :=
      (Equiv.permCongr e).injective hab
    simpa using DFunLike.congr_fun hperm (1 : Q)
  refine ⟨Nat.card Q, θ.comp φ₁, ?_⟩
  rintro ⟨x, hxH, hxeq⟩
  exact hφ₁ ⟨x, hxH, hθ_inj hxeq⟩

/-- A subgroup `H ≤ G` is separable if and only if every `g ∉ H` is separated from `H` by a
homomorphism into a finite symmetric group `Equiv.Perm (Fin m)`. -/
theorem isSeparable_iff_exists_perm_fin_hom (H : Subgroup G) :
    H.IsSeparable ↔
      ∀ g ∉ H, ∃ (m : ℕ) (φ : G →* Equiv.Perm (Fin m)), φ g ∉ H.map φ := by
  refine ⟨fun hH _ hg ↦ hH.exists_perm_fin_hom_notMem_map hg, fun h ↦ ?_⟩
  rw [isSeparable_iff]
  intro g hg
  obtain ⟨m, φ, hφ⟩ := h g hg
  exact ⟨(H.map φ).comap φ, inferInstance, Subgroup.le_comap_map φ H, hφ⟩

/-- A subgroup `H ≤ G` is separable if and only if every `g ∉ H` is separated from `H` by a
homomorphism into a small finite group `Q : Type`. -/
theorem isSeparable_iff_exists_finite_group_hom (H : Subgroup G) :
    H.IsSeparable ↔
      ∀ g ∉ H, ∃ Q : Type, Exists (α := Group Q) fun _ ↦ Finite Q ∧ ∃ φ : G →* Q,
        φ g ∉ H.map φ := by
  rw [isSeparable_iff_exists_perm_fin_hom]
  refine forall₂_congr fun g _ ↦ ⟨?_, ?_⟩
  · rintro ⟨m, φ, hφ⟩
    exact ⟨Equiv.Perm (Fin m), inferInstance, inferInstance, φ, hφ⟩
  · rintro ⟨Q, hgrp, hfin, φ, hφ⟩
    let _ : Group Q := hgrp
    have : Finite Q := hfin
    let e : Q ≃ Fin (Nat.card Q) := Finite.equivFin Q
    let cHom : Equiv.Perm Q →* Equiv.Perm (Fin (Nat.card Q)) :=
      { toFun := Equiv.permCongr e
        map_one' := by ext x; simp
        map_mul' := fun σ τ ↦ by ext x; simp }
    let θ : Q →* Equiv.Perm (Fin (Nat.card Q)) := cHom.comp (MulAction.toPermHom Q Q)
    have hθ_inj : Function.Injective θ := fun a b hab ↦ by
      simpa using DFunLike.congr_fun ((Equiv.permCongr e).injective hab) (1 : Q)
    refine ⟨Nat.card Q, θ.comp φ, ?_⟩
    rintro ⟨x, hxH, hxeq⟩
    exact hφ ⟨x, hxH, hθ_inj hxeq⟩

end PermSeparation

end Subgroup

namespace Group

/-- Subgroup separability (`Group.IsLERF`) pulls back along injective group homomorphisms. -/
theorem IsLERF.of_injective {G : Type u} {G' : Type v} [Group G] [Group G'] [IsLERF G]
    (f : G' →* G) (hf : Function.Injective f) : IsLERF G' :=
  (isLERF_congr (MonoidHom.ofInjective hf)).mpr inferInstance

end Group

/-! ### Partial-Permutation Completion on Finite Action Subsets -/

/-- Given a permutation `e : Equiv.Perm Ω` and a finite subset `X : Set Ω`, the partial bijection
induced by `e` on `X` extends to a full permutation `σ : Equiv.Perm X` satisfying `σ x = y`
whenever `x, y : X` satisfy `e x = y`. -/
theorem Equiv.Perm.exists_perm_subtype_extending {Ω : Type*} (e : Equiv.Perm Ω) (X : Set Ω)
    [Finite X] :
    ∃ σ : Equiv.Perm X, ∀ x y : X, e (x : Ω) = (y : Ω) → σ x = y := by
  let D := { x : X // e (x : Ω) ∈ X }
  let f : D → X := fun a ↦ a.val
  let g : D → X := fun a ↦ ⟨e (a.val : Ω), a.property⟩
  have hf : Function.Injective f := fun _ _ h ↦ Subtype.ext h
  have hg : Function.Injective g := fun _ _ h ↦
    Subtype.ext (Subtype.ext (e.injective (congrArg Subtype.val h)))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  refine ⟨σ, fun x y hxy ↦ ?_⟩
  have hx : e (x : Ω) ∈ X := hxy.symm ▸ y.property
  exact (hσ ⟨x, hx⟩).trans (Subtype.ext hxy)

/-- If `σ : Equiv.Perm X` extends the partial transitions of `e : Equiv.Perm Ω` within `X`, then
`σ⁻¹` likewise extends the partial transitions of `e⁻¹` within `X`. -/
theorem Equiv.Perm.inv_apply_eq_of_apply_eq {Ω : Type*} {e : Equiv.Perm Ω} {X : Set Ω}
    {σ : Equiv.Perm X} (hσ : ∀ x y : X, e (x : Ω) = (y : Ω) → σ x = y) {x y : X}
    (h : e⁻¹ (x : Ω) = (y : Ω)) :
    σ⁻¹ x = y := by
  have hey : e (y : Ω) = (x : Ω) := by simpa using congrArg e h.symm
  have hσy : σ y = x := hσ y x hey
  simp [← hσy]

/-- Given a left group action of `G` on `Ω`, an element `g : G`, and a finite subset `X : Set Ω`,
there exists a permutation `σ : Equiv.Perm X` satisfying `σ x = y` whenever `x, y : X` satisfy
`g • (x : Ω) = (y : Ω)`. -/
theorem MulAction.exists_perm_subtype_smul_eq {G Ω : Type*} [Group G] [MulAction G Ω] (g : G)
    (X : Set Ω) [Finite X] :
    ∃ σ : Equiv.Perm X, ∀ x y : X, g • (x : Ω) = (y : Ω) → σ x = y :=
  Equiv.Perm.exists_perm_subtype_extending (MulAction.toPerm g) X

/-- If `σ : Equiv.Perm X` agrees with left action by `g : G` on all transitions within `X`, then
`σ⁻¹` agrees with left action by `g⁻¹` on all transitions within `X`. -/
theorem MulAction.inv_perm_subtype_apply_eq_of_smul_eq {G Ω : Type*} [Group G] [MulAction G Ω]
    {g : G} {X : Set Ω} {σ : Equiv.Perm X}
    (hσ : ∀ x y : X, g • (x : Ω) = (y : Ω) → σ x = y) {x y : X}
    (h : g⁻¹ • (x : Ω) = (y : Ω)) :
    σ⁻¹ x = y :=
  Equiv.Perm.inv_apply_eq_of_apply_eq (e := MulAction.toPerm g) hσ h

/-! ### Word Suffix Lists and Coset Tracking in Free Groups -/

namespace FreeGroup

section WordSuffixes

variable {α : Type u}

/-- The list of elements of `FreeGroup α` represented by all suffixes of a signed word
`w : List (α × Bool)`, ordered from the full word down to the empty suffix `1`. -/
def wordSuffixes : List (α × Bool) → List (FreeGroup α)
  | [] => [1]
  | p :: l => FreeGroup.mk (p :: l) :: wordSuffixes l

/-- The suffix list of the empty signed word is `[1]`. -/
@[simp, grind =]
theorem wordSuffixes_nil : wordSuffixes ([] : List (α × Bool)) = [1] := by rfl

/-- The suffix list of `p :: l` prepends `FreeGroup.mk (p :: l)` to `wordSuffixes l`. -/
@[simp, grind =]
theorem wordSuffixes_cons (p : α × Bool) (l : List (α × Bool)) :
    wordSuffixes (p :: l) = FreeGroup.mk (p :: l) :: wordSuffixes l := by rfl

/-- The identity element `1` belongs to `FreeGroup.wordSuffixes w` for every signed word `w`. -/
theorem one_mem_wordSuffixes (w : List (α × Bool)) : (1 : FreeGroup α) ∈ wordSuffixes w := by
  induction w with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The free-group element `FreeGroup.mk w` belongs to `FreeGroup.wordSuffixes w`. -/
theorem mk_mem_wordSuffixes (w : List (α × Bool)) : FreeGroup.mk w ∈ wordSuffixes w := by
  cases w with
  | nil => simp [one_eq_mk]
  | cons _ _ => simp

/-- Every suffix element of `l` is also a suffix element of `p :: l`. -/
theorem mem_wordSuffixes_cons_of_mem {p : α × Bool} {l : List (α × Bool)} {u : FreeGroup α}
    (hu : u ∈ wordSuffixes l) : u ∈ wordSuffixes (p :: l) := by
  rw [wordSuffixes_cons]
  exact List.mem_cons_of_mem _ hu

/-- The set of free-group elements appearing in `FreeGroup.wordSuffixes w` is finite. -/
theorem finite_setOf_mem_wordSuffixes (w : List (α × Bool)) :
    ({ u : FreeGroup α | u ∈ wordSuffixes w }).Finite := by
  classical
  exact (wordSuffixes w).toFinset.finite_toSet.subset fun _ hu ↦ List.mem_toFinset.mpr hu

/-- **Coset Tracking Along Word Suffixes**: if `H ≤ FreeGroup α`, `X ⊆ FreeGroup α ⧸ H` contains the
identity coset `c₀ = 1 H`, and `π : α → Equiv.Perm X` extends the partial left-translation action
of each generator on `X`, then for every signed word `w` whose suffix cosets all lie in `X`,
evaluating `FreeGroup.lift π (FreeGroup.mk w)` at `c₀` yields the coset `(FreeGroup.mk w :
FreeGroup α ⧸ H)`. -/
theorem coe_lift_mk_apply_eq_mk_coset {H : Subgroup (FreeGroup α)} {X : Set (FreeGroup α ⧸ H)}
    {c₀ : X} (hc₀ : (c₀ : FreeGroup α ⧸ H) = ((1 : FreeGroup α) : FreeGroup α ⧸ H))
    {π : α → Equiv.Perm X}
    (hπ : ∀ (a : α) (x y : X),
      FreeGroup.of a • (x : FreeGroup α ⧸ H) = (y : FreeGroup α ⧸ H) → π a x = y)
    (w : List (α × Bool)) (hw : ∀ u ∈ wordSuffixes w, (u : FreeGroup α ⧸ H) ∈ X) :
    (((FreeGroup.lift π (FreeGroup.mk w)) c₀ : X) : FreeGroup α ⧸ H) =
      (FreeGroup.mk w : FreeGroup α ⧸ H) := by
  induction w with
  | nil =>
    rw [← one_eq_mk, _root_.map_one, Equiv.Perm.one_apply, hc₀]
  | cons p l ih =>
    rcases p with ⟨a, b⟩
    have hl : ∀ u ∈ wordSuffixes l, (u : FreeGroup α ⧸ H) ∈ X :=
      fun u hu ↦ hw u (mem_wordSuffixes_cons_of_mem hu)
    let xl : X := (FreeGroup.lift π (FreeGroup.mk l)) c₀
    have hxl : (xl : FreeGroup α ⧸ H) = (FreeGroup.mk l : FreeGroup α ⧸ H) := ih hl
    let yw : X := ⟨(FreeGroup.mk ((a, b) :: l) : FreeGroup α ⧸ H), hw _ (mk_mem_wordSuffixes _)⟩
    cases b with
    | false =>
      have hmk : FreeGroup.mk ((a, false) :: l) = (FreeGroup.of a)⁻¹ * FreeGroup.mk l := rfl
      have hstep : (FreeGroup.of a)⁻¹ • (xl : FreeGroup α ⧸ H) = (yw : FreeGroup α ⧸ H) := by
        rw [hxl]; rfl
      have hperm : (π a)⁻¹ xl = yw :=
        MulAction.inv_perm_subtype_apply_eq_of_smul_eq (hπ a) hstep
      have hval : (FreeGroup.lift π (FreeGroup.mk ((a, false) :: l))) c₀ = (π a)⁻¹ xl := by
        rw [hmk, _root_.map_mul, _root_.map_inv, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply]
      rw [hval, hperm]
    | true =>
      have hmk : FreeGroup.mk ((a, true) :: l) = FreeGroup.of a * FreeGroup.mk l := rfl
      have hstep : FreeGroup.of a • (xl : FreeGroup α ⧸ H) = (yw : FreeGroup α ⧸ H) := by
        rw [hxl]; rfl
      have hperm : π a xl = yw := hπ a xl yw hstep
      have hval : (FreeGroup.lift π (FreeGroup.mk ((a, true) :: l))) c₀ = π a xl := by
        rw [hmk, _root_.map_mul, FreeGroup.lift_apply_of, Equiv.Perm.mul_apply]
      rw [hval, hperm]

/-- Under the hypotheses of `FreeGroup.coe_lift_mk_apply_eq_mk_coset`, any word `w` with
`FreeGroup.mk w ∈ H` whose suffix cosets lie in `X` fixes the base coset `c₀`. -/
theorem lift_mk_apply_eq_of_mem {H : Subgroup (FreeGroup α)} {X : Set (FreeGroup α ⧸ H)} {c₀ : X}
    (hc₀ : (c₀ : FreeGroup α ⧸ H) = ((1 : FreeGroup α) : FreeGroup α ⧸ H))
    {π : α → Equiv.Perm X}
    (hπ : ∀ (a : α) (x y : X),
      FreeGroup.of a • (x : FreeGroup α ⧸ H) = (y : FreeGroup α ⧸ H) → π a x = y)
    (w : List (α × Bool)) (hw : ∀ u ∈ wordSuffixes w, (u : FreeGroup α ⧸ H) ∈ X)
    (hmem : FreeGroup.mk w ∈ H) :
    (FreeGroup.lift π (FreeGroup.mk w)) c₀ = c₀ := by
  apply Subtype.ext
  rw [coe_lift_mk_apply_eq_mk_coset hc₀ hπ w hw, hc₀, QuotientGroup.eq]
  simpa using H.inv_mem hmem

/-- Under the hypotheses of `FreeGroup.coe_lift_mk_apply_eq_mk_coset`, any word `w` with
`FreeGroup.mk w ∉ H` whose suffix cosets lie in `X` moves the base coset `c₀`. -/
theorem lift_mk_apply_ne_of_notMem {H : Subgroup (FreeGroup α)} {X : Set (FreeGroup α ⧸ H)}
    {c₀ : X} (hc₀ : (c₀ : FreeGroup α ⧸ H) = ((1 : FreeGroup α) : FreeGroup α ⧸ H))
    {π : α → Equiv.Perm X}
    (hπ : ∀ (a : α) (x y : X),
      FreeGroup.of a • (x : FreeGroup α ⧸ H) = (y : FreeGroup α ⧸ H) → π a x = y)
    (w : List (α × Bool)) (hw : ∀ u ∈ wordSuffixes w, (u : FreeGroup α ⧸ H) ∈ X)
    (hnotMem : FreeGroup.mk w ∉ H) :
    (FreeGroup.lift π (FreeGroup.mk w)) c₀ ≠ c₀ := by
  intro heq
  apply hnotMem
  have hcoset : (FreeGroup.mk w : FreeGroup α ⧸ H) = ((1 : FreeGroup α) : FreeGroup α ⧸ H) := by
    rw [← coe_lift_mk_apply_eq_mk_coset hc₀ hπ w hw, heq, hc₀]
  rw [QuotientGroup.eq] at hcoset
  simpa using H.inv_mem hcoset

end WordSuffixes

/-! ### Marshall Hall's Subgroup Separability Theorem (1949) -/

/-- **Marshall Hall's Subgroup Separability Theorem (1949)**: every finitely generated subgroup `H`
of `FreeGroup α` on an arbitrary generator type `α` is separable in `FreeGroup α`. -/
theorem isSeparable_of_fg {α : Type u} (H : Subgroup (FreeGroup α)) (hH : H.FG) :
    H.IsSeparable := by
  rw [Subgroup.isSeparable_iff]
  intro v hv
  obtain ⟨S₀, hS₀, hS₀_fin⟩ := (Subgroup.fg_iff H).mp hH
  let rep : FreeGroup α → List (α × Bool) := fun g ↦ (Quot.exists_rep g).choose
  have hrep : ∀ g : FreeGroup α, FreeGroup.mk (rep g) = g :=
    fun g ↦ (Quot.exists_rep g).choose_spec
  let S : Set (FreeGroup α) := insert v S₀
  have hS_fin : S.Finite := hS₀_fin.insert v
  let X : Set (FreeGroup α ⧸ H) :=
    ⋃ g ∈ S, (fun u : FreeGroup α ↦ (u : FreeGroup α ⧸ H)) '' { u | u ∈ wordSuffixes (rep g) }
  have hX_fin : X.Finite :=
    hS_fin.biUnion fun g _ ↦ (finite_setOf_mem_wordSuffixes (rep g)).image _
  have : Finite X := hX_fin.to_subtype
  have : Finite (Equiv.Perm X) :=
    Finite.of_injective (fun σ : Equiv.Perm X ↦ (σ : X → X)) DFunLike.coe_injective
  have hmem_X : ∀ {g : FreeGroup α}, g ∈ S →
      ∀ u ∈ wordSuffixes (rep g), (u : FreeGroup α ⧸ H) ∈ X :=
    fun hg u hu ↦ Set.mem_biUnion hg ⟨u, hu, rfl⟩
  have hc₀_mem : ((1 : FreeGroup α) : FreeGroup α ⧸ H) ∈ X :=
    hmem_X (Set.mem_insert v _) 1 (one_mem_wordSuffixes (rep v))
  let c₀ : X := ⟨((1 : FreeGroup α) : FreeGroup α ⧸ H), hc₀_mem⟩
  choose π hπ using fun a : α ↦ MulAction.exists_perm_subtype_smul_eq (FreeGroup.of a) X
  let K : Subgroup (FreeGroup α) :=
    (MulAction.stabilizer (Equiv.Perm X) c₀).comap (FreeGroup.lift π)
  refine ⟨K, inferInstance, ?_, ?_⟩
  · rw [← hS₀, Subgroup.closure_le]
    intro u hu
    have huH : FreeGroup.mk (rep u) ∈ H := by
      rw [hrep u, ← hS₀]
      exact Subgroup.subset_closure hu
    have hfix :=
      lift_mk_apply_eq_of_mem (c₀ := c₀) rfl hπ (rep u) (hmem_X (Set.mem_insert_of_mem v hu)) huH
    rwa [hrep u] at hfix
  · have hvH : FreeGroup.mk (rep v) ∉ H := by rwa [hrep v]
    have hmove :=
      lift_mk_apply_ne_of_notMem (c₀ := c₀) rfl hπ (rep v) (hmem_X (Set.mem_insert v _)) hvH
    rwa [hrep v] at hmove

/-- Every free group `FreeGroup α` on an arbitrary generator type `α` is subgroup separable
(`Group.IsLERF`). -/
instance instIsLERF (α : Type u) : Group.IsLERF (FreeGroup α) :=
  (Group.isLERF_iff).mpr isSeparable_of_fg

/-- Every finitely generated subgroup of `FreeGroup α` is closed in the profinite topology on
`FreeGroup α`. -/
theorem isClosed_profiniteTopology_of_fg {α : Type u} (H : Subgroup (FreeGroup α)) (hH : H.FG) :
    @IsClosed (FreeGroup α) (Group.profiniteTopology (FreeGroup α)) (H : Set (FreeGroup α)) :=
  (Subgroup.isSeparable_iff_isClosed_profiniteTopology H).mp (isSeparable_of_fg H hH)

/-- Every group embedding into `FreeGroup α` via an injective homomorphism is subgroup separable
(`Group.IsLERF`). -/
theorem isLERF_of_injective {G : Type v} [Group G] {α : Type u} (f : G →* FreeGroup α)
    (hf : Function.Injective f) : Group.IsLERF G :=
  Group.IsLERF.of_injective f hf

end FreeGroup

namespace IsFreeGroup

/-- **Marshall Hall's Theorem for Abstract Free Groups**: every group `G` admitting a free group
basis (`[IsFreeGroup G]`) is subgroup separable (`Group.IsLERF`), and hence residually finite via
`Group.IsLERF.toResiduallyFinite`. -/
instance instIsLERF (G : Type u) [Group G] [IsFreeGroup G] : Group.IsLERF G :=
  (Group.isLERF_congr (IsFreeGroup.toFreeGroup G)).mpr inferInstance

/-- Every finitely generated subgroup of an abstract free group `G` (`[IsFreeGroup G]`) is
separable in `G`. -/
theorem isSeparable_of_fg {G : Type u} [Group G] [IsFreeGroup G] (H : Subgroup G) (hH : H.FG) :
    H.IsSeparable :=
  hH.isSeparable

/-- Every finitely generated subgroup of an abstract free group `G` (`[IsFreeGroup G]`) is closed in
`Group.profiniteTopology G`. -/
theorem isClosed_profiniteTopology_of_fg {G : Type u} [Group G] [IsFreeGroup G] (H : Subgroup G)
    (hH : H.FG) : @IsClosed G (Group.profiniteTopology G) (H : Set G) :=
  (Subgroup.isSeparable_iff_isClosed_profiniteTopology H).mp hH.isSeparable

/-- Every abstract free group `G` (`[IsFreeGroup G]`) is residually finite. -/
theorem residuallyFinite (G : Type u) [Group G] [IsFreeGroup G] : Group.ResiduallyFinite G :=
  inferInstance

/-- **Subgroup Separability of Groups Embedding into Free Groups**: every group `G` admitting an
injective group homomorphism into an abstract free group `F` (`[IsFreeGroup F]`) is subgroup
separable (`Group.IsLERF`). -/
theorem isLERF_of_injective {G : Type v} {F : Type u} [Group G] [Group F] [IsFreeGroup F]
    (f : G →* F) (hf : Function.Injective f) : Group.IsLERF G :=
  Group.IsLERF.of_injective f hf

/-- If `G` embeds into an abstract free group `F` (`[IsFreeGroup F]`), then every finitely generated
subgroup `H ≤ G` and outside element `g ∉ H` are separated by a homomorphism into a finite
symmetric group `Equiv.Perm (Fin m)`. -/
theorem exists_perm_fin_hom_notMem_map_of_injective {G : Type v} {F : Type u} [Group G] [Group F]
    [IsFreeGroup F] (f : G →* F) (hf : Function.Injective f) {H : Subgroup G} (hH : H.FG)
    {g : G} (hg : g ∉ H) :
    ∃ (m : ℕ) (φ : G →* Equiv.Perm (Fin m)), φ g ∉ H.map φ := by
  have : Group.IsLERF G := isLERF_of_injective f hf
  exact hH.isSeparable.exists_perm_fin_hom_notMem_map hg

end IsFreeGroup

/-! ### Concrete Nontrivial Positive and Negative Subgroup Witnesses -/

namespace FreeGroup

/-- In `FreeGroup (Fin 2)`, the cyclic subgroup generated by `FreeGroup.of 0` is nontrivial. -/
theorem zpowers_of_zero_ne_bot : Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) ≠ ⊥ := by
  intro h
  have hmem : FreeGroup.of (0 : Fin 2) ∈ (⊥ : Subgroup (FreeGroup (Fin 2))) :=
    h ▸ Subgroup.mem_zpowers (FreeGroup.of (0 : Fin 2))
  let ε₀ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ ↦ Multiplicative.ofAdd 1
  have hε := congrArg (fun w ↦ Multiplicative.toAdd (ε₀ w)) (Subgroup.mem_bot.mp hmem)
  simp [ε₀] at hε

/-- In `FreeGroup (Fin 2)`, the cyclic subgroup generated by `FreeGroup.of 0` is proper. -/
theorem zpowers_of_zero_ne_top : Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) ≠ ⊤ := by
  intro h
  have hmem : FreeGroup.of (1 : Fin 2) ∈ Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) :=
    h ▸ Subgroup.mem_top _
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
  let ε₁ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun i ↦ if i = 1 then Multiplicative.ofAdd 1 else 1
  have hε := congrArg (fun w ↦ Multiplicative.toAdd (ε₁ w)) hn
  simp [ε₁] at hε

/-- Positive witness: `Subgroup.zpowers (FreeGroup.of (0 : Fin 2))` is a nontrivial proper
separable subgroup of `FreeGroup (Fin 2)`. -/
theorem isSeparable_zpowers_of_zero :
    (Subgroup.zpowers (FreeGroup.of (0 : Fin 2))).IsSeparable :=
  isSeparable_of_fg _ ((Subgroup.fg_iff _).mpr
    ⟨{FreeGroup.of (0 : Fin 2)}, (Subgroup.zpowers_eq_closure _).symm, Set.finite_singleton _⟩)

/-- Topological witness: `Subgroup.zpowers (FreeGroup.of (0 : Fin 2))` is closed in the profinite
topology on `FreeGroup (Fin 2)`. -/
theorem isClosed_profiniteTopology_zpowers_of_zero :
    @IsClosed (FreeGroup (Fin 2)) (Group.profiniteTopology (FreeGroup (Fin 2)))
      (Subgroup.zpowers (FreeGroup.of (0 : Fin 2)) : Set (FreeGroup (Fin 2))) :=
  (Subgroup.isSeparable_iff_isClosed_profiniteTopology _).mp isSeparable_zpowers_of_zero

end FreeGroup

namespace Subgroup

/-- Every finite-index subgroup of the divisible group `Multiplicative ℚ` equals `⊤`. -/
theorem eq_top_of_finiteIndex_multiplicative_rat (K : Subgroup (Multiplicative ℚ))
    [K.FiniteIndex] : K = ⊤ := by
  rw [eq_top_iff']
  intro x
  let N := K.normalCore
  have : Finite (Multiplicative ℚ ⧸ N) := Subgroup.finite_quotient_of_finiteIndex
  let m : ℕ := Nat.card (Multiplicative ℚ ⧸ N)
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let y : Multiplicative ℚ := Multiplicative.ofAdd (Multiplicative.toAdd x / m)
  have hym : y ^ m = x := by
    apply Multiplicative.toAdd.injective
    simp [y, mul_div_cancel₀ _ hm0]
  have hq : ((x : Multiplicative ℚ ⧸ N)) = 1 := by
    rw [← hym, QuotientGroup.mk_pow]
    exact pow_card_eq_one'
  exact K.normalCore_le ((QuotientGroup.eq_one_iff x).mp hq)

/-- The cyclic subgroup `Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ))` of `Multiplicative ℚ` is
nontrivial. -/
theorem zpowers_multiplicative_rat_one_ne_bot :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ)) ≠ ⊥ := by
  intro h
  have hmem : Multiplicative.ofAdd (1 : ℚ) ∈ (⊥ : Subgroup (Multiplicative ℚ)) :=
    h ▸ Subgroup.mem_zpowers (Multiplicative.ofAdd (1 : ℚ))
  exact one_ne_zero (Multiplicative.ofAdd.injective (Subgroup.mem_bot.mp hmem))

/-- The cyclic subgroup `Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ))` of `Multiplicative ℚ` is
proper, as it excludes `Multiplicative.ofAdd (1 / 2 : ℚ)`. -/
theorem zpowers_multiplicative_rat_one_ne_top :
    Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ)) ≠ ⊤ := by
  intro h
  have hmem : Multiplicative.ofAdd (1 / 2 : ℚ) ∈
      Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ)) := h ▸ Subgroup.mem_top _
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hmem
  have hq : (z : ℚ) = 1 / 2 := by simpa using congrArg Multiplicative.toAdd hz
  have hmul : ((2 * z : ℤ) : ℚ) = 1 := by
    push_cast
    rw [hq]
    exact mul_one_div_cancel (by decide : (2 : ℚ) ≠ 0)
  have hz_eq : 2 * z = 1 := by exact_mod_cast hmul
  omega

/-- Contrast witness: the nontrivial proper cyclic subgroup
`Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ))` of `Multiplicative ℚ` is finitely generated yet
not separable. -/
theorem not_isSeparable_zpowers_multiplicative_rat_one :
    ¬ (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ))).IsSeparable := by
  rw [isSeparable_iff]
  intro hsep
  have hne := zpowers_multiplicative_rat_one_ne_top
  rw [Ne, eq_top_iff', not_forall] at hne
  obtain ⟨g, hg⟩ := hne
  obtain ⟨K, hKfin, -, hgK⟩ := hsep g hg
  have : K.FiniteIndex := hKfin
  rw [eq_top_of_finiteIndex_multiplicative_rat K] at hgK
  exact hgK (Subgroup.mem_top g)

/-- Topological contrast witness: `Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ))` is not closed
in the profinite topology on `Multiplicative ℚ`. -/
theorem not_isClosed_profiniteTopology_zpowers_multiplicative_rat_one :
    ¬ @IsClosed (Multiplicative ℚ) (Group.profiniteTopology (Multiplicative ℚ))
      (Subgroup.zpowers (Multiplicative.ofAdd (1 : ℚ)) : Set (Multiplicative ℚ)) :=
  mt (isSeparable_iff_isClosed_profiniteTopology _).mpr
    not_isSeparable_zpowers_multiplicative_rat_one

end Subgroup

