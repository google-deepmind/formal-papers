module

public import PaperLib.LinearAlgebra.Projectivization.Frame
public import PaperLib.LinearAlgebra.Projectivization.Subspace

/-!
# Projective Collineations and Induced Subspace Lattice Isomorphisms

Coordinate-free collineation theory on `ℙ K V` over division rings `[DivisionRing K]` and
`[DivisionRing L]`: the join-line collineation predicate `Projectivization.IsCollineation`,
closure under inversion, composition, and semilinear equivalences (`semilinearMapEquiv` and
`mapEquiv`), the direct image subspace `Projectivization.IsCollineation.mapSubspace`, the induced
complete-lattice isomorphism `Projectivization.IsCollineation.subspaceOrderIso`, and preservation
of `Subspace.span`, `joinLine`, `Independent` (over arbitrary and `Fin 3` index types),
`InGeneralPosition`, `IsCollinear`, finite `Module.finrank`, and natural-number `Module.rank` lower
bounds.

## Main declarations

* `Projectivization.mem_joinLine_self_iff`: characterization `r ∈ joinLine p p ↔ r = p`.
* `Projectivization.IsCollineation`, `Projectivization.isCollineation_def`,
  `Projectivization.isCollineation_iff`, `Projectivization.IsCollineation.mem_joinLine_iff`,
  `Projectivization.IsCollineation.refl`, `Projectivization.IsCollineation.symm`,
  `Projectivization.isCollineation_symm_iff`, `Projectivization.IsCollineation.trans`,
  `Projectivization.IsCollineation.semilinearMapEquiv`, `Projectivization.IsCollineation.mapEquiv`:
  collineation predicate and invariance properties.
* `Projectivization.IsCollineation.mapSubspace`,
  `Projectivization.IsCollineation.coe_mapSubspace`,
  `Projectivization.IsCollineation.mem_mapSubspace_iff`,
  `Projectivization.IsCollineation.subspaceOrderIso`,
  `Projectivization.IsCollineation.subspaceOrderIso_span`,
  `Projectivization.IsCollineation.subspaceOrderIso_joinLine`:
  direct image subspaces and complete-lattice isomorphism `Subspace K V ≃o Subspace L W`.
* `Projectivization.IsCollineation.independent_comp_iff`,
  `Projectivization.IsCollineation.independent_fin_three_iff`,
  `Projectivization.IsCollineation.inGeneralPosition_comp_iff`,
  `Projectivization.IsCollineation.finite_subspaceOrderIso_iff`,
  `Projectivization.IsCollineation.finrank_subspaceOrderIso`,
  `Projectivization.IsCollineation.isCollinear_image_iff`,
  `Projectivization.IsCollineation.le_rank_iff`:
  preservation of independence, general position, collinearity, finite subspace dimension, and
  rank lower bounds.

## References

* Ljiljana Arambašić, Alexander Guterman, Bojan Kuzma, Rajna Rajić, Svetlana Zhilina, *What does
  Birkhoff-James orthogonality know about the norm?*, arXiv:2109.09414 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section CollineationBasic

variable {K L M V W U : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing M]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] [AddCommGroup U] [Module M U]

/-- A point lies on the self-join `joinLine p p` if and only if it equals `p`. -/
theorem mem_joinLine_self_iff {p r : ℙ K V} : r ∈ joinLine p p ↔ r = p := by
  rw [joinLine_self]
  induction r using ind with | h vr hvr =>
  induction p using ind with | h vp hvp =>
  rw [← Subspace.mem_submodule_iff _ hvr, Subspace.submodule_span_singleton, submodule_mk,
    ← mk_eq_mk_iff_mem_span hvr hvp]

/-- A bijection `T : ℙ K V ≃ ℙ L W` is a **collineation** if it preserves and reflects join-line
membership: `r ∈ joinLine p q ↔ T r ∈ joinLine (T p) (T q)` for all `p, q, r`. -/
def IsCollineation (T : ℙ K V ≃ ℙ L W) : Prop :=
  ∀ p q r : ℙ K V, r ∈ joinLine p q ↔ T r ∈ joinLine (T p) (T q)

/-- Definitional unfolding of `Projectivization.IsCollineation`. -/
theorem isCollineation_def (T : ℙ K V ≃ ℙ L W) :
    IsCollineation T = ∀ p q r : ℙ K V, r ∈ joinLine p q ↔ T r ∈ joinLine (T p) (T q) := rfl

/-- Characterization of `Projectivization.IsCollineation` by join-line preservation. -/
@[simp, grind =] theorem isCollineation_iff {T : ℙ K V ≃ ℙ L W} :
    IsCollineation T ↔ ∀ p q r : ℙ K V, r ∈ joinLine p q ↔ T r ∈ joinLine (T p) (T q) :=
  Iff.rfl

/-- Applying a collineation `T` preserves and reflects membership in `joinLine p q`. -/
theorem IsCollineation.mem_joinLine_iff {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    (p q r : ℙ K V) : T r ∈ joinLine (T p) (T q) ↔ r ∈ joinLine p q := (hT p q r).symm

/-- The identity equivalence on `ℙ K V` is a collineation. -/
theorem IsCollineation.refl : IsCollineation (Equiv.refl (ℙ K V)) :=
  fun _ _ _ ↦ Iff.rfl

/-- The inverse equivalence `T.symm` of a collineation `T` is a collineation. -/
theorem IsCollineation.symm {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T) :
    IsCollineation T.symm := fun p q r ↦ by
  simpa only [Equiv.apply_symm_apply] using (hT (T.symm p) (T.symm q) (T.symm r)).symm

/-- An equivalence `T.symm` is a collineation if and only if `T` is a collineation. -/
theorem isCollineation_symm_iff {T : ℙ K V ≃ ℙ L W} :
    IsCollineation T.symm ↔ IsCollineation T :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- The composition `T₁.trans T₂` of two collineations is a collineation. -/
theorem IsCollineation.trans {T₁ : ℙ K V ≃ ℙ L W} {T₂ : ℙ L W ≃ ℙ M U}
    (h₁ : IsCollineation T₁) (h₂ : IsCollineation T₂) : IsCollineation (T₁.trans T₂) :=
  fun p q r ↦ (h₁ p q r).trans (h₂ (T₁ p) (T₁ q) (T₁ r))

/-- Every projective equivalence `semilinearMapEquiv e` induced by a semilinear isomorphism
`e : V ≃ₛₗ[σ] W` over a division-ring isomorphism is a collineation. -/
theorem IsCollineation.semilinearMapEquiv {σ : K →+* L} {τ : L →+* K}
    [RingHomInvPair σ τ] [RingHomInvPair τ σ] (e : V ≃ₛₗ[σ] W) :
    IsCollineation (Projectivization.semilinearMapEquiv e) := by
  intro p q r
  have himg : Subspace.map e.toLinearMap e.injective (joinLine p q) =
      joinLine (Projectivization.semilinearMapEquiv e p)
        (Projectivization.semilinearMapEquiv e q) := by
    apply Subspace.submodule.injective
    rw [Subspace.submodule_map, submodule_joinLine, Submodule.map_sup, submodule_joinLine,
      semilinearMapEquiv_apply, semilinearMapEquiv_apply, Projectivization.submodule_map,
      Projectivization.submodule_map]
  rw [← himg, Subspace.mem_map_iff]
  refine ⟨fun hr ↦ ⟨r, hr, rfl⟩, fun ⟨r', hr', hr'r⟩ ↦ ?_⟩
  have hinj : Function.Injective (map e.toLinearMap e.injective) :=
    (Projectivization.semilinearMapEquiv e).injective
  exact hinj hr'r ▸ hr'

/-- Every projective equivalence `mapEquiv e` induced by a `K`-linear isomorphism `e : V ≃ₗ[K] V'`
is a collineation. -/
theorem IsCollineation.mapEquiv {V' : Type*} [AddCommGroup V'] [Module K V'] (e : V ≃ₗ[K] V') :
    IsCollineation (Projectivization.mapEquiv e) :=
  IsCollineation.semilinearMapEquiv e

end CollineationBasic

section SubspaceLattice

variable {K L M V W U : Type*} [DivisionRing K] [DivisionRing L] [DivisionRing M]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module L W] [AddCommGroup U] [Module M U]

private lemma mk_add_mem_joinLine {R E : Type*} [DivisionRing R] [AddCommGroup E] [Module R E]
    {v w : E} (hv : v ≠ 0) (hw : w ≠ 0) (hvw : v + w ≠ 0) :
    mk R (v + w) hvw ∈ joinLine (mk R v hv) (mk R w hw) := by
  rw [← Subspace.mem_submodule_iff _ hvw, submodule_joinLine, submodule_mk, submodule_mk]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
    (Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))

/-- Direct image `T '' A` of a projective subspace `A : Subspace K V` under a collineation `T`,
forming a projective subspace in `Subspace L W`. -/
def IsCollineation.mapSubspace {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    (A : Subspace K V) : Subspace L W where
  carrier := T '' (A : Set (ℙ K V))
  mem_add' v w hv hw hvw := by
    rintro ⟨p, hp, hTp⟩ ⟨q, hq, hTq⟩
    have hmem : mk L (v + w) hvw ∈ joinLine (T p) (T q) := by
      rw [hTp, hTq]; exact mk_add_mem_joinLine hv hw hvw
    have hpre : T.symm (mk L (v + w) hvw) ∈ joinLine p q :=
      (hT p q (T.symm (mk L (v + w) hvw))).mpr (by simpa only [Equiv.apply_symm_apply] using hmem)
    exact ⟨T.symm (mk L (v + w) hvw), joinLine_le_iff.mpr ⟨hp, hq⟩ hpre, T.apply_symm_apply _⟩

/-- The carrier set of `hT.mapSubspace A` is `T '' A`. -/
@[simp, grind =] theorem IsCollineation.coe_mapSubspace {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    (A : Subspace K V) :
    (hT.mapSubspace A : Set (ℙ L W)) = T '' (A : Set (ℙ K V)) := rfl

/-- A point `q` lies in `hT.mapSubspace A` if and only if `T.symm q ∈ A`. -/
@[simp, grind =] theorem IsCollineation.mem_mapSubspace_iff {T : ℙ K V ≃ ℙ L W}
    (hT : IsCollineation T) (A : Subspace K V) {q : ℙ L W} :
    q ∈ hT.mapSubspace A ↔ T.symm q ∈ A := by
  rw [← SetLike.mem_coe, hT.coe_mapSubspace]
  exact ⟨fun ⟨p, hp, hpq⟩ ↦ by simpa [← hpq] using hp,
    fun hq ↦ ⟨T.symm q, hq, T.apply_symm_apply q⟩⟩

/-- Every collineation `T : ℙ K V ≃ ℙ L W` induces an order isomorphism
`Subspace K V ≃o Subspace L W` sending each projective subspace `A` to `hT.mapSubspace A`. -/
def IsCollineation.subspaceOrderIso {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T) :
    Subspace K V ≃o Subspace L W where
  toFun := hT.mapSubspace
  invFun := hT.symm.mapSubspace
  left_inv A := by ext p; simp
  right_inv B := by ext q; simp
  map_rel_iff' {A₁ A₂} := by
    change (hT.mapSubspace A₁ : Set (ℙ L W)) ⊆ hT.mapSubspace A₂ ↔
      (A₁ : Set (ℙ K V)) ⊆ A₂
    rw [hT.coe_mapSubspace, hT.coe_mapSubspace]
    exact Set.image_subset_image_iff T.injective

/-- The carrier set of `hT.subspaceOrderIso A` is the direct image `T '' A`. -/
@[simp, grind =] theorem IsCollineation.coe_subspaceOrderIso_apply {T : ℙ K V ≃ ℙ L W}
    (hT : IsCollineation T) (A : Subspace K V) :
    (hT.subspaceOrderIso A : Set (ℙ L W)) = T '' (A : Set (ℙ K V)) := rfl

/-- A point `q` lies in `hT.subspaceOrderIso A` if and only if `T.symm q ∈ A`. -/
@[simp, grind =] theorem IsCollineation.mem_subspaceOrderIso_iff {T : ℙ K V ≃ ℙ L W}
    (hT : IsCollineation T) (A : Subspace K V) {q : ℙ L W} :
    q ∈ hT.subspaceOrderIso A ↔ T.symm q ∈ A :=
  hT.mem_mapSubspace_iff A

/-- Applying `T` preserves and reflects membership in `A` via `hT.subspaceOrderIso A`. -/
@[grind =] theorem IsCollineation.apply_mem_subspaceOrderIso_iff {T : ℙ K V ≃ ℙ L W}
    (hT : IsCollineation T) (A : Subspace K V) {p : ℙ K V} :
    T p ∈ hT.subspaceOrderIso A ↔ p ∈ A := by
  simp

/-- The inverse of `hT.subspaceOrderIso` is `hT.symm.subspaceOrderIso`. -/
@[simp] theorem IsCollineation.subspaceOrderIso_symm {T : ℙ K V ≃ ℙ L W}
    (hT : IsCollineation T) :
    hT.subspaceOrderIso.symm = hT.symm.subspaceOrderIso := rfl

/-- The subspace order isomorphism induced by the identity collineation is the identity. -/
@[simp] theorem IsCollineation.subspaceOrderIso_refl :
    (IsCollineation.refl (K := K) (V := V)).subspaceOrderIso = OrderIso.refl (Subspace K V) := by
  ext A p; simp

/-- Functoriality of `IsCollineation.subspaceOrderIso` under composition of collineations. -/
theorem IsCollineation.subspaceOrderIso_trans {T₁ : ℙ K V ≃ ℙ L W} {T₂ : ℙ L W ≃ ℙ M U}
    (h₁ : IsCollineation T₁) (h₂ : IsCollineation T₂) :
    (h₁.trans h₂).subspaceOrderIso = h₁.subspaceOrderIso.trans h₂.subspaceOrderIso := by
  ext A q; simp

/-- A collineation maps the projective span `Subspace.span S` to `Subspace.span (T '' S)`. -/
@[simp, grind =] theorem IsCollineation.subspaceOrderIso_span {T : ℙ K V ≃ ℙ L W}
    (hT : IsCollineation T) (S : Set (ℙ K V)) :
    hT.subspaceOrderIso (Subspace.span S) = Subspace.span (T '' S) := by
  refine le_antisymm ?_ (Subspace.span_le_subspace_iff.mpr ?_)
  · rw [← hT.subspaceOrderIso.le_symm_apply, Subspace.span_le_subspace_iff]
    intro p hp
    rw [SetLike.mem_coe, hT.subspaceOrderIso_symm, hT.symm.mem_subspaceOrderIso_iff,
      Equiv.symm_symm]
    exact Subspace.subset_span (T '' S) ⟨p, hp, rfl⟩
  · rw [hT.coe_subspaceOrderIso_apply]
    exact Set.image_mono (Subspace.subset_span S)

/-- A collineation maps `joinLine p q` to `joinLine (T p) (T q)`. -/
@[simp, grind =] theorem IsCollineation.subspaceOrderIso_joinLine {T : ℙ K V ≃ ℙ L W}
    (hT : IsCollineation T) (p q : ℙ K V) :
    hT.subspaceOrderIso (joinLine p q) = joinLine (T p) (T q) := by
  rw [joinLine_def, joinLine_def, hT.subspaceOrderIso_span, Set.image_pair]

private lemma iSupIndep_map_orderIso {ι α β : Type*} [CompleteLattice α] [CompleteLattice β]
    (e : α ≃o β) (t : ι → α) : iSupIndep (fun i ↦ e (t i)) ↔ iSupIndep t := by
  simp only [iSupIndep_def, disjoint_iff, ← e.map_iSup, ← e.map_inf, ← e.map_bot,
    e.injective.eq_iff]

/-- A collineation preserves and reflects projective independence of arbitrary point families. -/
theorem IsCollineation.independent_comp_iff {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    {ι : Type*} (f : ι → ℙ K V) :
    Independent (T ∘ f) ↔ Independent f := by
  have hL : iSupIndep (fun i ↦ (T (f i)).submodule) ↔
      iSupIndep (fun i ↦ Subspace.span {T (f i)}) := by
    have hcongr : (fun i ↦ (T (f i)).submodule) =
        (fun i ↦ Subspace.submodule (Subspace.span {T (f i)})) := by
      ext1 i; rw [Subspace.submodule_span_singleton]
    rw [hcongr]
    exact iSupIndep_map_orderIso Subspace.submodule (fun i ↦ Subspace.span {T (f i)})
  have hK : iSupIndep (fun i ↦ (f i).submodule) ↔ iSupIndep (fun i ↦ Subspace.span {f i}) := by
    have hcongr : (fun i ↦ (f i).submodule) =
        (fun i ↦ Subspace.submodule (Subspace.span {f i})) := by
      ext1 i; rw [Subspace.submodule_span_singleton]
    rw [hcongr]
    exact iSupIndep_map_orderIso Subspace.submodule (fun i ↦ Subspace.span {f i})
  have hTspan : (fun i ↦ Subspace.span {T (f i)}) =
      (fun i ↦ hT.subspaceOrderIso (Subspace.span {f i})) := by
    ext1 i; rw [hT.subspaceOrderIso_span, Set.image_singleton]
  rw [independent_iff_iSupIndep, independent_iff_iSupIndep]
  change iSupIndep (fun i ↦ (T (f i)).submodule) ↔ iSupIndep (fun i ↦ (f i).submodule)
  rw [hL, hK, hTspan]
  exact iSupIndep_map_orderIso hT.subspaceOrderIso (fun i ↦ Subspace.span {f i})

/-- A collineation preserves and reflects projective independence of triples indexed by `Fin 3`. -/
theorem IsCollineation.independent_fin_three_iff {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    (p q r : ℙ K V) :
    Independent ![T p, T q, T r] ↔ Independent ![p, q, r] := by
  have hcomp : T ∘ ![p, q, r] = ![T p, T q, T r] := by ext i; fin_cases i <;> rfl
  rw [← hcomp]
  exact hT.independent_comp_iff ![p, q, r]

/-- A collineation preserves and reflects `m`-general position for every `m : ℕ`. -/
theorem IsCollineation.inGeneralPosition_comp_iff {T : ℙ K V ≃ ℙ L W}
    (hT : IsCollineation T) {ι : Type*} {m : ℕ} (f : ι → ℙ K V) :
    InGeneralPosition m (T ∘ f) ↔ InGeneralPosition m f := by
  simp only [inGeneralPosition_iff]
  exact forall₂_congr fun s _ ↦ hT.independent_comp_iff (fun i : s ↦ f i.val)

private lemma linearIndependent_of_independent_vec {R E : Type*} [DivisionRing R] [AddCommGroup E]
    [Module R E] {ι : Type*} {p : ι → ℙ R E} (hp : Independent p) {w : ι → E}
    (hw : ∀ i, w i ≠ 0) (hmk : ∀ i, mk R (w i) (hw i) = p i) :
    LinearIndependent R w := by
  choose a ha using fun i ↦ exists_smul_eq_mk_rep R (w i) (hw i)
  have hrep : (Projectivization.rep ∘ p) = fun i ↦ (a i : R) • w i := by
    ext i; rw [Function.comp_apply, ← hmk i, ← ha i, Units.smul_def]
  have hli := independent_iff.mp hp
  rw [hrep] at hli
  convert hli.units_smul a⁻¹ using 1
  ext i; simp [← Units.smul_def]

private lemma finite_and_finrank_subspaceOrderIso {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    (M : Subspace K V) [Module.Finite K M.submodule] :
    Module.Finite L (hT.subspaceOrderIso M).submodule ∧
      Module.finrank L (hT.subspaceOrderIso M).submodule = Module.finrank K M.submodule := by
  let n := Module.finrank K M.submodule
  let b := Module.finBasis K M.submodule
  have hbv : ∀ i : Fin n, (b i : V) ≠ 0 := fun i ↦ Subtype.coe_injective.ne (b.ne_zero i)
  let p : Fin n → ℙ K V := fun i ↦ mk K (b i : V) (hbv i)
  have hp_ind : Independent p :=
    Independent.mk (fun i ↦ (b i : V)) hbv
      (b.linearIndependent.map' M.submodule.subtype (Submodule.ker_subtype _))
  have hp_span : Subspace.span (Set.range p) = M := by
    apply Subspace.submodule.injective
    rw [Subspace.submodule_span, iSup_range]
    have hsup : (⨆ i : Fin n, (p i).submodule) =
        Submodule.span K (Set.range fun i ↦ (b i : V)) := by
      rw [Submodule.span_eq_iSup_of_singleton_spans, iSup_range]
      exact iSup_congr fun i ↦ submodule_mk (b i : V) (hbv i)
    rw [hsup, show (Set.range fun i ↦ (b i : V)) = M.submodule.subtype '' Set.range b by
      rw [← Set.range_comp]; rfl, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hTp_ind : Independent (T ∘ p) := (hT.independent_comp_iff p).mpr hp_ind
  have hTp_span : (hT.subspaceOrderIso M).submodule =
      Submodule.span L (Set.range fun i ↦ (T (p i)).rep) := by
    rw [← hp_span, hT.subspaceOrderIso_span, Subspace.submodule_span_eq_span_rep, ← Set.range_comp,
      ← Set.range_comp]
    rfl
  let w : Fin n → (hT.subspaceOrderIso M).submodule := fun i ↦
    ⟨(T (p i)).rep, hTp_span ▸ Submodule.subset_span ⟨i, rfl⟩⟩
  have hw_li : LinearIndependent L w :=
    (linearIndependent_of_independent_vec hTp_ind (fun i ↦ (T (p i)).rep_ne_zero)
      (fun i ↦ (T (p i)).mk_rep)).of_comp (hT.subspaceOrderIso M).submodule.subtype
  have hw_sp : ⊤ ≤ Submodule.span L (Set.range w) := by
    intro x _
    have hx : (x : W) ∈ Submodule.span L (Set.range fun i ↦ (T (p i)).rep) := hTp_span ▸ x.property
    have hsp_eq : Submodule.span L (Set.range fun i ↦ (T (p i)).rep) =
        (Submodule.span L (Set.range w)).map (hT.subspaceOrderIso M).submodule.subtype := by
      rw [Submodule.map_span, ← Set.range_comp]; rfl
    rw [hsp_eq] at hx
    obtain ⟨y, hy, hyx⟩ := Submodule.mem_map.mp hx
    exact Subtype.ext hyx ▸ hy
  let bW : Module.Basis (Fin n) L (hT.subspaceOrderIso M).submodule := Module.Basis.mk hw_li hw_sp
  exact ⟨Module.Finite.of_basis bW, by simp [Module.finrank_eq_card_basis bW, n]⟩

/-- A collineation preserves and reflects finite-dimensionality of projective subspaces. -/
theorem IsCollineation.finite_subspaceOrderIso_iff {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    (M : Subspace K V) :
    Module.Finite L (hT.subspaceOrderIso M).submodule ↔ Module.Finite K M.submodule := by
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ (finite_and_finrank_subspaceOrderIso hT M).1⟩
  have hback := (finite_and_finrank_subspaceOrderIso hT.symm (hT.subspaceOrderIso M)).1
  have hsymm : hT.symm.subspaceOrderIso (hT.subspaceOrderIso M) = M := by
    rw [← hT.subspaceOrderIso_symm]
    exact hT.subspaceOrderIso.symm_apply_apply M
  rwa [hsymm] at hback

/-- A collineation preserves the vector-space `Module.finrank` of every finite-dimensional
projective subspace `M`. -/
theorem IsCollineation.finrank_subspaceOrderIso {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    (M : Subspace K V) [Module.Finite K M.submodule] :
    Module.finrank L (hT.subspaceOrderIso M).submodule = Module.finrank K M.submodule :=
  (finite_and_finrank_subspaceOrderIso hT M).2

/-- A collineation preserves and reflects projective collinearity of subsets. -/
theorem IsCollineation.isCollinear_image_iff {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T)
    (S : Set (ℙ K V)) : IsCollinear (T '' S) ↔ IsCollinear S := by
  rw [isCollinear_iff_span, isCollinear_iff_span, ← hT.subspaceOrderIso_span,
    hT.finite_subspaceOrderIso_iff]
  exact and_congr_right fun _ ↦ by rw [hT.finrank_subspaceOrderIso (Subspace.span S)]

/-- For every `n : ℕ`, a collineation `T : ℙ K V ≃ ℙ L W` preserves and reflects the lower bound
`(n : Cardinal) ≤ Module.rank`. -/
theorem IsCollineation.le_rank_iff {T : ℙ K V ≃ ℙ L W} (hT : IsCollineation T) (n : ℕ) :
    (n : Cardinal) ≤ Module.rank L W ↔ (n : Cardinal) ≤ Module.rank K V := by
  rw [Module.le_rank_iff, Module.le_rank_iff]
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨v, hv⟩ ↦ ?_⟩
  · have hw0 : ∀ i, w i ≠ 0 := fun i ↦ hw.ne_zero i
    let q : Fin n → ℙ L W := fun i ↦ mk L (w i) (hw0 i)
    exact ⟨fun i ↦ (T.symm (q i)).rep,
      independent_iff.mp ((hT.symm.independent_comp_iff q).mpr (Independent.mk w hw0 hw))⟩
  · have hv0 : ∀ i, v i ≠ 0 := fun i ↦ hv.ne_zero i
    let p : Fin n → ℙ K V := fun i ↦ mk K (v i) (hv0 i)
    exact ⟨fun i ↦ (T (p i)).rep,
      independent_iff.mp ((hT.independent_comp_iff p).mpr (Independent.mk v hv0 hv))⟩

end SubspaceLattice

end Projectivization
