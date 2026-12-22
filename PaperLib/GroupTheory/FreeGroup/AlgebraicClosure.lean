module

public import PaperLib.GroupTheory.FreeGroup.KuroshFreeFactor
public import PaperLib.GroupTheory.FreeGroup.SchreierRank

/-!
# Normal Subgroups of Free Groups and Algebraic Closure

This module proves that nontrivial finitely generated normal subgroups of free groups have finite
index, and develops the algebraic closure of subgroups in finitely generated free groups following
Miasnikov--Ventura--Weil: idempotence, free-factor characterization, transitivity inside free
factors, intermediate-subgroup invariance, compatibility with internal free products, and
algebraicity of finite-index subgroups.

## Main definitions

* `Subgroup.IsAlgebraicIn K`: `K ≤ G` is algebraic in `G`, i.e., the only free factor of `G`
  containing `K` is `⊤`.
* `Subgroup.algebraicClosure K`: the intersection of all free factors of `G` containing `K`.

## Main results

* `IsFreeGroup.finiteIndex_of_fg_of_normal`: every nontrivial finitely generated normal subgroup
  of a free group has finite index.
* `IsFreeGroup.eq_top_of_isFreeFactor_of_finiteIndex`: finite-index free factors of finitely
  generated free groups equal `⊤`.
* `IsFreeGroup.algebraicClosure_isFreeFactor`, `IsFreeGroup.isAlgebraicIn_algebraicClosure`,
  `IsFreeGroup.algebraicClosure_subgroupOf_eq`, `IsFreeGroup.algebraicClosure_eq_of_intermediate`,
  `IsFreeGroup.algebraicClosure_iSup_of_coprodI_bijective`,
  `IsFreeGroup.bijective_coprodI_algebraicClosure_iSup`, `IsFreeGroup.isAlgebraicIn_of_finiteIndex`:
  fundamental properties of the algebraic closure.

## Axioms

All results in this module rely only on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* A. Miasnikov, E. Ventura, and P. Weil, *Algebraic extensions in free groups*, Geometric Group
  Theory, Trends in Mathematics, Birkhäuser, 2007, Section 3.4.
* Shrinit Singh, *Subgroup measures and profinite rigidity in free groups*, arXiv:2602.12815
  (2026) (source licensed under CC BY 4.0).
-/

public section

universe u

/-! ### 1. Finite-Index Theorem for Finitely Generated Normal Subgroups of Free Groups -/

section NormalFiniteIndex

open CategoryTheory CategoryTheory.ActionCategory Quiver

private noncomputable def wordProd {G : Type u} [Group G] [IsFreeGroup G] :
    List (IsFreeGroup.Generators G × Bool) → G
  | [] => 1
  | (a, true) :: t => wordProd t * IsFreeGroup.of a
  | (a, false) :: t => wordProd t * (IsFreeGroup.of a)⁻¹

private lemma wordProd_append {G : Type u} [Group G] [IsFreeGroup G]
    (w₁ w₂ : List (IsFreeGroup.Generators G × Bool)) :
    wordProd (w₁ ++ w₂) = wordProd w₂ * wordProd w₁ := by
  induction w₁ with
  | nil => simp [wordProd]
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    cases b <;> simp [wordProd, ih, mul_assoc]

private lemma exists_wordProd_eq {G : Type u} [Group G] [IsFreeGroup G] (g : G) :
    ∃ w : List (IsFreeGroup.Generators G × Bool), wordProd w = g := by
  obtain ⟨L, hL⟩ := Quot.exists_rep (IsFreeGroup.toFreeGroup G g)
  refine ⟨L.reverse, ?_⟩
  have h1 : ∀ M : List (IsFreeGroup.Generators G × Bool),
      wordProd M.reverse = (IsFreeGroup.toFreeGroup G).symm (FreeGroup.mk M) := by
    intro M
    induction M with
    | nil =>
      change (1 : G) = (IsFreeGroup.toFreeGroup G).symm 1
      simp
    | cons p t ih =>
      rcases p with ⟨a, b⟩
      have hcons : FreeGroup.mk ((a, b) :: t) = FreeGroup.mk [(a, b)] * FreeGroup.mk t := rfl
      rw [List.reverse_cons, wordProd_append, hcons, map_mul, ih]
      cases b
      · simp only [wordProd, one_mul]
        have hinv : (IsFreeGroup.toFreeGroup G).symm (FreeGroup.mk [(a, false)]) =
            (IsFreeGroup.of a)⁻¹ := by
          have : FreeGroup.mk [(a, false)] = (FreeGroup.of a)⁻¹ := rfl
          rw [this, map_inv]
          rfl
        rw [hinv]
      · simp only [wordProd, one_mul]
        have hpos : (IsFreeGroup.toFreeGroup G).symm (FreeGroup.mk [(a, true)]) =
            IsFreeGroup.of a := rfl
        rw [hpos]
  rw [h1 L]
  change (IsFreeGroup.toFreeGroup G).symm (Quot.mk FreeGroup.Red.Step L) = g
  rw [hL, MulEquiv.symm_apply_apply]

private noncomputable def prefixProd {G : Type u} [Group G] [IsFreeGroup G] :
    (w : List (IsFreeGroup.Generators G × Bool)) → Fin w.length → G
  | (_, true) :: _, ⟨0, _⟩ => 1
  | (a, false) :: _, ⟨0, _⟩ => (IsFreeGroup.of a)⁻¹
  | (a, true) :: t, ⟨k + 1, hk⟩ =>
      prefixProd t ⟨k, Nat.lt_of_succ_lt_succ hk⟩ * IsFreeGroup.of a
  | (a, false) :: t, ⟨k + 1, hk⟩ =>
      prefixProd t ⟨k, Nat.lt_of_succ_lt_succ hk⟩ * (IsFreeGroup.of a)⁻¹

private lemma exists_nonTree_edge_of_loopOfHom_ne_one {G : Type u} [Group G] [IsFreeGroup G]
    {A : Type u} [MulAction G A]
    (T : WideSubquiver (Symmetrify (IsFreeGroupoid.Generators (ActionCategory G A))))
    [Arborescence T] (w : List (IsFreeGroup.Generators G × Bool)) (c y : A)
    (hy : wordProd w • c = y)
    (hne : IsFreeGroup.loopOfHom T
      (⟨wordProd w, hy⟩ : objEquiv G A c ⟶ objEquiv G A y) ≠ 1) :
    ∃ (k : Fin w.length)
      (e : ↥((wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T))ᶜ :
        Set (Total (IsFreeGroupoid.Generators (ActionCategory G A))))),
      e.val.left.back = prefixProd w k • c := by
  induction w generalizing c y with
  | nil =>
    exfalso
    apply hne
    have hcy : c = y := by simpa only [wordProd, one_smul] using hy
    subst hcy
    have hid : (⟨wordProd [], hy⟩ : objEquiv G A c ⟶ objEquiv G A c) = 𝟙 (objEquiv G A c) := rfl
    rw [hid]
    exact IsFreeGroup.loopOfHom_id T (objEquiv G A c)
  | cons p t ih =>
    rcases p with ⟨a, b⟩
    cases b with
    | true =>
      let c' : A := IsFreeGroup.of a • c
      have hy' : wordProd t • c' = y := by
        simpa only [wordProd, c', mul_smul] using hy
      let eGen : Total (IsFreeGroupoid.Generators (ActionCategory G A)) :=
        { left := objEquiv G A c
          right := objEquiv G A c'
          hom := ⟨a, rfl⟩ }
      let step : objEquiv G A c ⟶ objEquiv G A c' := IsFreeGroupoid.of eGen.hom
      let rest : objEquiv G A c' ⟶ objEquiv G A y := ⟨wordProd t, hy'⟩
      have hfac : (⟨wordProd ((a, true) :: t), hy⟩ :
          objEquiv G A c ⟶ objEquiv G A y) = step ≫ rest := rfl
      have hne' : IsFreeGroup.loopOfHom T rest *
          IsFreeGroup.loopOfHom T step ≠ 1 := by
        rw [← IsFreeGroup.loopOfHom_comp, ← hfac]
        exact hne
      by_cases hstep : IsFreeGroup.loopOfHom T step = 1
      · rw [hstep, mul_one] at hne'
        obtain ⟨k, e, he⟩ := ih c' y hy' hne'
        refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, e, ?_⟩
        simpa only [prefixProd, c', mul_smul] using he
      · have hnotmem : eGen ∉ wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T) := by
          intro hmem
          exact hstep (IsFreeGroup.loopOfHom_eq_id T eGen.hom hmem)
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨eGen, hnotmem⟩, ?_⟩
        change ((objEquiv G A) c).back = 1 • c
        rw [one_smul]
        rfl
    | false =>
      let c' : A := (IsFreeGroup.of a)⁻¹ • c
      have hy' : wordProd t • c' = y := by
        simpa only [wordProd, c', mul_smul] using hy
      let eGen : Total (IsFreeGroupoid.Generators (ActionCategory G A)) :=
        { left := objEquiv G A c'
          right := objEquiv G A c
          hom := ⟨a, smul_inv_smul (IsFreeGroup.of a) c⟩ }
      let step : objEquiv G A c ⟶ objEquiv G A c' := Groupoid.inv (IsFreeGroupoid.of eGen.hom)
      let rest : objEquiv G A c' ⟶ objEquiv G A y := ⟨wordProd t, hy'⟩
      have hfac : (⟨wordProd ((a, false) :: t), hy⟩ :
          objEquiv G A c ⟶ objEquiv G A y) = step ≫ rest := rfl
      have hne' : IsFreeGroup.loopOfHom T rest *
          IsFreeGroup.loopOfHom T step ≠ 1 := by
        rw [← IsFreeGroup.loopOfHom_comp, ← hfac]
        exact hne
      by_cases hstep : IsFreeGroup.loopOfHom T step = 1
      · rw [hstep, mul_one] at hne'
        obtain ⟨k, e, he⟩ := ih c' y hy' hne'
        refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, e, ?_⟩
        simpa only [prefixProd, c', mul_smul] using he
      · have hnotmem : eGen ∉ wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T) := by
          intro hmem
          apply hstep
          change IsFreeGroup.loopOfHom T
            (Groupoid.inv (IsFreeGroupoid.of eGen.hom)) = 1
          rw [IsFreeGroup.loopOfHom_inv,
            IsFreeGroup.loopOfHom_eq_id T eGen.hom hmem, inv_one]
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨eGen, hnotmem⟩, ?_⟩
        rfl

namespace IsFreeGroup

/-- Every nontrivial finitely generated normal subgroup of a free group has finite index. -/
theorem finiteIndex_of_fg_of_normal {G : Type u} [Group G] [IsFreeGroup G]
    {H : Subgroup G} (hH : H.FG) (hN : H.Normal) (hne : H ≠ ⊥) : H.FiniteIndex := by
  let _ : Groupoid (ActionCategory G (G ⧸ H)) := ActionCategory.instGroupoid
  let r : ActionCategory G (G ⧸ H) := objEquiv G (G ⧸ H) ↑(1 : G)
  have hConn : @IsConnected (ActionCategory G (G ⧸ H)) ActionCategory.instGroupoid.toCategory :=
    @IsConnected.of_induct (ActionCategory G (G ⧸ H)) ActionCategory.instGroupoid.toCategory r
      fun {p} hj₀ h j ↦ by
        obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G r.back j.back
        exact (h (⟨g, hg⟩ :
          @Quiver.Hom _ ActionCategory.instGroupoid.toCategory.toCategoryStruct.toQuiver r j)).mp
          hj₀
  let T := Quiver.geodesicSubtree (IsFreeGroupoid.toSymGen r)
  let S : Set (Total (IsFreeGroupoid.Generators (ActionCategory G (G ⧸ H)))) :=
    wideSubquiverEquivSetTotal (wideSubquiverSymmetrify T)
  have hFG_H : Group.FG H := (Group.fg_iff_subgroup_fg H).mpr hH
  let e0 := endMulEquivSubgroup H
  let e : End (IsFreeGroup.treeRoot T) ≃* H :=
    (MulEquiv.refl _).trans e0
  have hFG_End : Group.FG (End (IsFreeGroup.treeRoot T)) :=
    Group.fg_of_surjective (f := e.symm.toMonoidHom) e.symm.surjective
  have hFinCompl : Finite ↥(Sᶜ) := (spanningTreeEndBasis T).finite_of_fg
  have hExists : ∃ h ∈ H, h ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hne ((Subgroup.eq_bot_iff_forall H).mpr hall)
  obtain ⟨h, hhH, hh1⟩ := hExists
  obtain ⟨w, hw⟩ := exists_wordProd_eq h
  have hFix : ∀ c : G ⧸ H, wordProd w • c = c := by
    intro c
    induction c using Quotient.inductionOn with
    | h x =>
      change ((wordProd w * x : G) : G ⧸ H) = (x : G ⧸ H)
      rw [hw, QuotientGroup.eq]
      have hx : x⁻¹ * (h⁻¹ * x) ∈ H := by
        simpa only [mul_assoc] using hN.conj_mem' h⁻¹ (H.inv_mem hhH) x
      simpa only [mul_inv_rev, mul_assoc] using hx
  have hMap : ∀ c : G ⧸ H,
      ∃ p : Fin w.length × ↥(Sᶜ), p.2.val.left.back = prefixProd w p.1 • c := by
    intro c
    have hmc_ne : (⟨wordProd w, hFix c⟩ : objEquiv G (G ⧸ H) c ⟶ objEquiv G (G ⧸ H) c) ≠
        𝟙 (objEquiv G (G ⧸ H) c) := by
      intro hEq
      have hval : wordProd w = 1 := congrArg (fun f ↦ f.hom) hEq
      exact hh1 (hw.symm.trans hval)
    have hloop : IsFreeGroup.loopOfHom T
        (⟨wordProd w, hFix c⟩ : objEquiv G (G ⧸ H) c ⟶ objEquiv G (G ⧸ H) c) ≠ 1 :=
      loopOfHom_ne_one_of_ne_id T hmc_ne
    obtain ⟨k, e, he⟩ := exists_nonTree_edge_of_loopOfHom_ne_one T w c c (hFix c) hloop
    exact ⟨(k, e), he⟩
  choose f hf using hMap
  have hf_inj : Function.Injective f := by
    intro c₁ c₂ hEq
    have h1 := hf c₁
    have h2 := hf c₂
    rw [hEq] at h1
    have hsmul : prefixProd w (f c₂).1 • c₁ = prefixProd w (f c₂).1 • c₂ := h1.symm.trans h2
    exact MulAction.injective (prefixProd w (f c₂).1) hsmul
  have hFinQuot : Finite (G ⧸ H) := Finite.of_injective f hf_inj
  exact Subgroup.finiteIndex_of_finite_quotient

/-- A finite-index free factor of a finitely generated free group must be the whole group. -/
theorem eq_top_of_isFreeFactor_of_finiteIndex {G : Type u} [Group G] [IsFreeGroup G]
    [Group.FG G] {H : Subgroup G} (hH : Group.IsFreeFactor G H) [H.FiniteIndex] : H = ⊤ := by
  have : Group.FG H := hH.group_fg
  have hle : Group.rank H ≤ Group.rank G := rank_le_of_isFreeFactor hH
  have hsch := IsFreeGroup.rank_subgroup_add_index_eq H
  have hidx_pos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  rcases Nat.lt_trichotomy (Group.rank G) 1 with hG0 | hG1 | hG2
  · have hGzero : Group.rank G = 0 := Nat.lt_one_iff.mp hG0
    have : Subsingleton G := Group.rank_eq_zero_iff.mp hGzero
    exact Subgroup.eq_top_of_card_eq _ (by simp)
  · rw [hG1, mul_one] at hsch
    have hrH : Group.rank H = Group.rank G := by omega
    exact eq_top_of_isFreeFactor_of_rank_eq hH hrH
  · have hidx_eq : H.index = 1 := by
      have : (H.index - 1) * (Group.rank G - 1) = 0 := by
        zify [Nat.one_le_of_lt hidx_pos, Nat.one_le_of_lt hG2] at hsch hle ⊢
        nlinarith
      rcases mul_eq_zero.mp this with h1 | h2
      · omega
      · omega
    exact Subgroup.index_eq_one.mp hidx_eq

end IsFreeGroup

end NormalFiniteIndex

/-! ### 2. Algebraic Subgroups and Algebraic Closure -/

namespace Subgroup

section AlgebraicClosureBasic

variable {G : Type u} [Group G]

/-- A subgroup `K ≤ G` is *algebraic* in `G` if the only free factor of `G` containing `K` is `⊤`.
-/
def IsAlgebraicIn (K : Subgroup G) : Prop :=
  ∀ A : Subgroup G, Group.IsFreeFactor G A → K ≤ A → A = ⊤

/-- Definitional unfolding of `Subgroup.IsAlgebraicIn`. -/
theorem isAlgebraicIn_def (K : Subgroup G) :
    K.IsAlgebraicIn = ∀ A : Subgroup G, Group.IsFreeFactor G A → K ≤ A → A = ⊤ := by
  rw [IsAlgebraicIn]

/-- Characterization of `Subgroup.IsAlgebraicIn`. -/
@[simp, grind =]
theorem isAlgebraicIn_iff (K : Subgroup G) :
    K.IsAlgebraicIn ↔ ∀ A : Subgroup G, Group.IsFreeFactor G A → K ≤ A → A = ⊤ := by
  rw [IsAlgebraicIn]

/-- The *algebraic closure* of `K ≤ G` is the intersection of all free factors of `G` containing
`K`. -/
def algebraicClosure (K : Subgroup G) : Subgroup G :=
  sInf { A : Subgroup G | Group.IsFreeFactor G A ∧ K ≤ A }

/-- Definitional unfolding of `Subgroup.algebraicClosure`. -/
theorem algebraicClosure_def (K : Subgroup G) :
    algebraicClosure K = sInf { A : Subgroup G | Group.IsFreeFactor G A ∧ K ≤ A } := by
  rw [algebraicClosure]

/-- Every subgroup is contained in its algebraic closure. -/
theorem le_algebraicClosure (K : Subgroup G) : K ≤ algebraicClosure K :=
  le_sInf fun _ hA ↦ hA.2

/-- Every free factor containing `K` contains the algebraic closure of `K`. -/
theorem algebraicClosure_le_of_isFreeFactor {K A : Subgroup G} (hA : Group.IsFreeFactor G A)
    (hKA : K ≤ A) : algebraicClosure K ≤ A :=
  sInf_le ⟨hA, hKA⟩

/-- Characterization of when `algebraicClosure K ≤ A` for a free factor `A`. -/
theorem algebraicClosure_le_iff {K A : Subgroup G} (hA : Group.IsFreeFactor G A) :
    algebraicClosure K ≤ A ↔ K ≤ A :=
  ⟨le_trans (le_algebraicClosure K), algebraicClosure_le_of_isFreeFactor hA⟩

/-- Monotonicity of `Subgroup.algebraicClosure`. -/
theorem algebraicClosure_mono {K₁ K₂ : Subgroup G} (h : K₁ ≤ K₂) :
    algebraicClosure K₁ ≤ algebraicClosure K₂ :=
  le_sInf fun _ hA ↦ algebraicClosure_le_of_isFreeFactor hA.1 (le_trans h hA.2)

/-- Every free factor is its own algebraic closure. -/
theorem algebraicClosure_eq_self_of_isFreeFactor {A : Subgroup G} (hA : Group.IsFreeFactor G A) :
    algebraicClosure A = A :=
  le_antisymm (algebraicClosure_le_of_isFreeFactor hA le_rfl) (le_algebraicClosure A)

/-- Isomorphism equivariance of `Subgroup.algebraicClosure`. -/
theorem algebraicClosure_map_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') (K : Subgroup G) :
    algebraicClosure (K.map (e : G →* G')) = (algebraicClosure K).map (e : G →* G') := by
  refine le_antisymm ?_ ?_
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    change e.symm y ∈ algebraicClosure K
    rw [algebraicClosure_def, Subgroup.mem_sInf]
    rintro A ⟨hA, hKA⟩
    have hAe : algebraicClosure (K.map (e : G →* G')) ≤ A.map (e : G →* G') :=
      algebraicClosure_le_of_isFreeFactor (hA.map_mulEquiv e) (Subgroup.map_mono hKA)
    obtain ⟨a, haA, hay⟩ := hAe hy
    have : e.symm y = a := by rw [← hay]; simp
    rwa [this]
  · rintro _ ⟨x, hx, rfl⟩
    change e x ∈ algebraicClosure (K.map (e : G →* G'))
    rw [algebraicClosure_def, Subgroup.mem_sInf]
    rintro B ⟨hB, hKB⟩
    have hB' : Group.IsFreeFactor G (B.map (e.symm : G' →* G)) := hB.map_mulEquiv e.symm
    have hKB' : K ≤ B.map (e.symm : G' →* G) := by
      intro z hz
      exact ⟨e z, hKB (Subgroup.mem_map_of_mem _ hz), by simp⟩
    obtain ⟨b, hbB, hbx⟩ := algebraicClosure_le_of_isFreeFactor hB' hKB' hx
    have : e x = b := by
      have : e (e.symm b) = e x := congrArg e hbx
      simpa using this.symm
    rwa [this]

end AlgebraicClosureBasic

end Subgroup

namespace IsFreeGroup

section AlgebraicClosureFreeGroup

variable {G : Type u} [Group G] [IsFreeGroup G]

/-- In a finitely generated free group `G`, the algebraic closure of any subgroup `K ≤ G` is
itself a free factor of `G`. -/
theorem algebraicClosure_isFreeFactor [Group.FG G] (K : Subgroup G) :
    Group.IsFreeFactor G (Subgroup.algebraicClosure K) := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ (A : Subgroup G) (hA : Group.IsFreeFactor G A), K ≤ A ∧ @Group.rank A _ hA.group_fg = n
  have hex : ∃ n, P n := ⟨@Group.rank (⊤ : Subgroup G) _
    (Group.isFreeFactor_top G).group_fg, ⊤, Group.isFreeFactor_top G, le_top, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨A₀, hA₀, hKA₀, hr₀⟩ := Nat.find_spec hex
  have hmin : ∀ B : Subgroup G, Group.IsFreeFactor G B → K ≤ B → A₀ ≤ B := by
    intro B hB hKB
    have hAB : Group.IsFreeFactor G (A₀ ⊓ B) := isFreeFactor_inf hA₀ hB
    have hKAB : K ≤ A₀ ⊓ B := le_inf hKA₀ hKB
    have _ : Group.FG ↥A₀ := hA₀.group_fg
    have _ : Group.FG ↥(A₀ ⊓ B) := hAB.group_fg
    have hle_min : n₀ ≤ Group.rank ↥(A₀ ⊓ B) := Nat.find_min' hex ⟨A₀ ⊓ B, hAB, hKAB, rfl⟩
    have hsub : Group.IsFreeFactor A₀ ((A₀ ⊓ B).subgroupOf A₀) := by
      simpa only [inf_comm] using isFreeFactor_inf_subgroupOf (B := A₀) hB
    have _ : Group.FG ↥((A₀ ⊓ B).subgroupOf A₀) := hsub.group_fg
    have _ : IsFreeGroup A₀ := inferInstance
    have heq_rank : Group.rank ↥((A₀ ⊓ B).subgroupOf A₀) = Group.rank ↥(A₀ ⊓ B) :=
      Group.rank_congr (Subgroup.subgroupOfEquivOfLe inf_le_left)
    have hle_A₀ : Group.rank ↥((A₀ ⊓ B).subgroupOf A₀) ≤ Group.rank ↥A₀ :=
      rank_le_of_isFreeFactor hsub
    have hrEq : Group.rank ↥((A₀ ⊓ B).subgroupOf A₀) = Group.rank ↥A₀ := by
      have hr₀' : Group.rank ↥A₀ = n₀ := hr₀
      omega
    have htop : (A₀ ⊓ B).subgroupOf A₀ = ⊤ := eq_top_of_isFreeFactor_of_rank_eq hsub hrEq
    intro x hxA₀
    have hmem : (⟨x, hxA₀⟩ : A₀) ∈ (A₀ ⊓ B).subgroupOf A₀ := by rw [htop]; trivial
    exact (Subgroup.mem_subgroupOf.mp hmem).2
  have heq : Subgroup.algebraicClosure K = A₀ :=
    le_antisymm (Subgroup.algebraicClosure_le_of_isFreeFactor hA₀ hKA₀)
      (le_sInf fun B hB ↦ hmin B hB.1 hB.2)
  rwa [heq]

/-- Idempotence of `Subgroup.algebraicClosure` in a finitely generated free group. -/
theorem algebraicClosure_idem [Group.FG G] (K : Subgroup G) :
    Subgroup.algebraicClosure (Subgroup.algebraicClosure K) = Subgroup.algebraicClosure K :=
  Subgroup.algebraicClosure_eq_self_of_isFreeFactor (algebraicClosure_isFreeFactor K)

/-- Every subgroup `K` is algebraic in its algebraic closure `Subgroup.algebraicClosure K`. -/
theorem isAlgebraicIn_algebraicClosure [Group.FG G] (K : Subgroup G) :
    (K.subgroupOf (Subgroup.algebraicClosure K)).IsAlgebraicIn := by
  intro B hB hKB
  have hmap : Group.IsFreeFactor G (B.map (Subgroup.algebraicClosure K).subtype) :=
    hB.map_subtype (algebraicClosure_isFreeFactor K)
  have hKle : K ≤ B.map (Subgroup.algebraicClosure K).subtype := by
    intro x hx
    exact ⟨⟨x, Subgroup.le_algebraicClosure K hx⟩, hKB hx, rfl⟩
  have hacl : Subgroup.algebraicClosure K ≤ B.map (Subgroup.algebraicClosure K).subtype :=
    Subgroup.algebraicClosure_le_of_isFreeFactor hmap hKle
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ _
  obtain ⟨⟨y, hy⟩, hyB, hyx⟩ := hacl hx
  have : (⟨x, hx⟩ : Subgroup.algebraicClosure K) = ⟨y, hy⟩ := Subtype.ext hyx.symm
  rwa [this]

/-- In a finitely generated free group, `algebraicClosure K = ⊤` iff `K.IsAlgebraicIn`. -/
theorem algebraicClosure_eq_top_iff [Group.FG G] (K : Subgroup G) :
    Subgroup.algebraicClosure K = ⊤ ↔ K.IsAlgebraicIn := by
  constructor
  · intro htop A hA hKA
    exact top_unique (htop ▸ Subgroup.algebraicClosure_le_of_isFreeFactor hA hKA)
  · intro halg
    exact halg (Subgroup.algebraicClosure K) (algebraicClosure_isFreeFactor K)
      (Subgroup.le_algebraicClosure K)

/-- **Transitivity of algebraic closure inside free factors**: if `P` is a free factor of a
finitely generated free group `G` and `K ≤ P`, then the algebraic closure of `K` in `P` coincides
with `(algebraicClosure K).subgroupOf P`. -/
theorem algebraicClosure_subgroupOf_eq [Group.FG G] {K P : Subgroup G} (hKP : K ≤ P)
    (hP : Group.IsFreeFactor G P) :
    (Subgroup.algebraicClosure K).subgroupOf P = Subgroup.algebraicClosure (K.subgroupOf P) := by
  have haclP : Subgroup.algebraicClosure K ≤ P :=
    Subgroup.algebraicClosure_le_of_isFreeFactor hP hKP
  have _ : Group.FG ↥P := hP.group_fg
  have _ : IsFreeGroup P := inferInstance
  refine le_antisymm ?_ ?_
  · have hFF : Group.IsFreeFactor P (Subgroup.algebraicClosure (K.subgroupOf P)) :=
      algebraicClosure_isFreeFactor (K.subgroupOf P)
    have hMapFF :
        Group.IsFreeFactor G ((Subgroup.algebraicClosure (K.subgroupOf P)).map P.subtype) :=
      hFF.map_subtype hP
    have hKle : K ≤ (Subgroup.algebraicClosure (K.subgroupOf P)).map P.subtype := by
      intro x hx
      exact ⟨⟨x, hKP hx⟩, Subgroup.le_algebraicClosure (K.subgroupOf P) hx, rfl⟩
    have hle := Subgroup.algebraicClosure_le_of_isFreeFactor hMapFF hKle
    intro ⟨x, hxP⟩ hx
    obtain ⟨⟨y, hyP⟩, hy, hyx⟩ := hle hx
    have : (⟨x, hxP⟩ : P) = ⟨y, hyP⟩ := Subtype.ext hyx.symm
    rwa [this]
  · have hSubFF : Group.IsFreeFactor P ((Subgroup.algebraicClosure K).subgroupOf P) :=
      isFreeFactor_of_le_isFreeFactor (algebraicClosure_isFreeFactor K) haclP
    have hSubLe : K.subgroupOf P ≤ (Subgroup.algebraicClosure K).subgroupOf P :=
      Subgroup.subgroupOf_mono P (Subgroup.le_algebraicClosure K)
    exact Subgroup.algebraicClosure_le_of_isFreeFactor hSubFF hSubLe

/-- **Intermediate subgroup invariance of algebraic closure**: if `G` is a finitely generated free
group and `K ≤ H` with `algebraicClosure K ≤ H`, then `(algebraicClosure K).subgroupOf H` equals
`algebraicClosure (K.subgroupOf H)`. -/
theorem algebraicClosure_eq_of_intermediate [Group.FG G] {K H : Subgroup G} (_hKH : K ≤ H)
    (hacl : Subgroup.algebraicClosure K ≤ H) :
    (Subgroup.algebraicClosure K).subgroupOf H = Subgroup.algebraicClosure (K.subgroupOf H) := by
  let A := Subgroup.algebraicClosure K
  let A' : Subgroup H := A.subgroupOf H
  have hA'FF : Group.IsFreeFactor H A' :=
    isFreeFactor_of_le_isFreeFactor (algebraicClosure_isFreeFactor K) hacl
  refine le_antisymm ?_
    (Subgroup.algebraicClosure_le_of_isFreeFactor hA'FF
      (Subgroup.subgroupOf_mono H (Subgroup.le_algebraicClosure K)))
  refine le_sInf ?_
  rintro B ⟨hBFF, hKB⟩
  have _ : IsFreeGroup H := inferInstance
  have hInfFF : Group.IsFreeFactor A' ((B ⊓ A').subgroupOf A') :=
    isFreeFactor_inf_subgroupOf (B := A') hBFF
  let e : A' ≃* A := Subgroup.subgroupOfEquivOfLe hacl
  have hMapFF : Group.IsFreeFactor A (((B ⊓ A').subgroupOf A').map (e : A' →* A)) :=
    hInfFF.map_mulEquiv e
  have hKsub : K.subgroupOf A ≤ ((B ⊓ A').subgroupOf A').map (e : A' →* A) := by
    intro ⟨x, hxA⟩ hxK
    refine ⟨⟨⟨x, hacl hxA⟩, hxA⟩, ⟨hKB hxK, hxA⟩, ?_⟩
    rfl
  have hTop := (isAlgebraicIn_algebraicClosure K) _ hMapFF hKsub
  intro y hyA'
  have hyMem : e ⟨y, hyA'⟩ ∈ ((B ⊓ A').subgroupOf A').map (e : A' →* A) := by rw [hTop]; trivial
  obtain ⟨z, hz, hze⟩ := hyMem
  have hzy : z = ⟨y, hyA'⟩ := e.injective hze
  subst hzy
  exact hz.1

/-- **Compatibility of algebraic closure with indexed free products**: if `G` is a finitely
generated free group, `A` is an indexed internal free product decomposition of `G`, and
`H i ≤ A i` for every `i`, then `algebraicClosure (⨆ i, H i) = ⨆ i, algebraicClosure (H i)`. -/
theorem algebraicClosure_iSup_of_coprodI_bijective [Group.FG G] {ι : Type*} {A : ι → Subgroup G}
    (hA : Function.Bijective (Monoid.CoprodI.lift fun i ↦ (A i).subtype))
    (H : ι → Subgroup G) (hHA : ∀ i, H i ≤ A i) :
    Subgroup.algebraicClosure (⨆ i, H i) = ⨆ i, Subgroup.algebraicClosure (H i) := by
  have hB_le : ∀ i, Subgroup.algebraicClosure (H i) ≤ A i := fun i ↦
    Subgroup.algebraicClosure_le_of_isFreeFactor
      (Group.IsFreeFactor.of_coprodI_bijective hA i) (hHA i)
  have hB_ff : ∀ i, Group.IsFreeFactor (A i) ((Subgroup.algebraicClosure (H i)).subgroupOf (A i)) :=
    fun i ↦ isFreeFactor_of_le_isFreeFactor (algebraicClosure_isFreeFactor (H i)) (hB_le i)
  simp_rw [Group.isFreeFactor_iff] at hB_ff
  choose C hC using hB_ff
  have hSig := Monoid.CoprodI.bijective_sigma_split hA
    (fun i ↦ (Subgroup.algebraicClosure (H i)).subgroupOf (A i)) C hC
  have hSupFF : Group.IsFreeFactor G (⨆ i, Subgroup.algebraicClosure (H i)) := by
    let S : Set (Σ _ : ι, Bool) := { p | p.2 = true }
    let F : (Σ _ : ι, Bool) → Subgroup G := fun p ↦
      if p.2 then ((Subgroup.algebraicClosure (H p.1)).subgroupOf (A p.1)).map (A p.1).subtype
      else (C p.1).map (A p.1).subtype
    have hS : Group.IsFreeFactor G (⨆ p ∈ S, F p) :=
      Group.IsFreeFactor.iSup_mem_of_coprodI_bijective hSig S
    have hEq : (⨆ p ∈ S, F p) = ⨆ i, Subgroup.algebraicClosure (H i) := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun ⟨i, b⟩ hb ↦ ?_
        have hb' : b = true := hb
        subst hb'
        simpa only [F, ↓reduceIte, Subgroup.map_subgroupOf_eq_of_le (hB_le i)] using
          le_iSup (fun j ↦ Subgroup.algebraicClosure (H j)) i
      · refine iSup_le fun i ↦ ?_
        have hle : F ⟨i, true⟩ ≤ ⨆ p ∈ S, F p := le_iSup₂ (f := fun p _ ↦ F p) ⟨i, true⟩ rfl
        simpa only [F, ↓reduceIte, Subgroup.map_subgroupOf_eq_of_le (hB_le i)] using hle
    rwa [hEq] at hS
  refine le_antisymm ?_ ?_
  · exact Subgroup.algebraicClosure_le_of_isFreeFactor hSupFF
      (iSup_mono fun i ↦ Subgroup.le_algebraicClosure (H i))
  · exact iSup_le fun i ↦ Subgroup.algebraicClosure_mono (le_iSup H i)

/-- In an indexed internal free product of a finitely generated free group `G`, the algebraic
closures of subgroups `H i ≤ A i` form an internal free product of
`algebraicClosure (⨆ j, H j)`. -/
theorem bijective_coprodI_algebraicClosure_iSup [Group.FG G] {ι : Type*}
    {A : ι → Subgroup G} (hA : Function.Bijective (Monoid.CoprodI.lift fun i ↦ (A i).subtype))
    (H : ι → Subgroup G) (hHA : ∀ i, H i ≤ A i) :
    Function.Bijective (Monoid.CoprodI.lift fun i ↦
      ((Subgroup.algebraicClosure (H i)).subgroupOf
        (Subgroup.algebraicClosure (⨆ j, H j))).subtype) := by
  have hB_le : ∀ i, Subgroup.algebraicClosure (H i) ≤ A i := fun i ↦
    Subgroup.algebraicClosure_le_of_isFreeFactor
      (Group.IsFreeFactor.of_coprodI_bijective hA i) (hHA i)
  have hB_ff : ∀ i, Group.IsFreeFactor (A i) ((Subgroup.algebraicClosure (H i)).subgroupOf (A i)) :=
    fun i ↦ isFreeFactor_of_le_isFreeFactor (algebraicClosure_isFreeFactor (H i)) (hB_le i)
  simp_rw [Group.isFreeFactor_iff] at hB_ff
  choose C hC using hB_ff
  have hSig := Monoid.CoprodI.bijective_sigma_split hA
    (fun i ↦ (Subgroup.algebraicClosure (H i)).subgroupOf (A i)) C hC
  have hSub := Monoid.CoprodI.bijective_subgroupOf_iSup hSig
    (f := fun i : ι ↦ (⟨i, true⟩ : Σ _ : ι, Bool)) fun _ _ hEq ↦ congrArg Sigma.fst hEq
  have hFac : ∀ i : ι,
      (if (⟨i, true⟩ : Σ _ : ι, Bool).2 then
          ((Subgroup.algebraicClosure (H i)).subgroupOf (A i)).map (A i).subtype
        else (C i).map (A i).subtype) = Subgroup.algebraicClosure (H i) := fun i ↦ by
    simp only [↓reduceIte, Subgroup.map_subgroupOf_eq_of_le (hB_le i)]
  have hSupEq : (⨆ k' : ι,
      if (⟨k', true⟩ : Σ _ : ι, Bool).2 then
          ((Subgroup.algebraicClosure (H k')).subgroupOf (A k')).map (A k').subtype
        else (C k').map (A k').subtype) = Subgroup.algebraicClosure (⨆ j, H j) := by
    have hFun : (fun k' : ι ↦
        if (⟨k', true⟩ : Σ _ : ι, Bool).2 then
            ((Subgroup.algebraicClosure (H k')).subgroupOf (A k')).map (A k').subtype
          else (C k').map (A k').subtype) = fun k' ↦ Subgroup.algebraicClosure (H k') :=
      funext hFac
    rw [hFun]
    exact (algebraicClosure_iSup_of_coprodI_bijective hA H hHA).symm
  have hIntEq : ∀ (P Q : Subgroup G) (hPQ : P = Q) (f₁ f₂ : ι → Subgroup G)
      (hf : ∀ i, f₁ i = f₂ i),
      Function.Bijective (Monoid.CoprodI.lift fun i ↦ ((f₁ i).subgroupOf P).subtype) →
      Function.Bijective (Monoid.CoprodI.lift fun i ↦ ((f₂ i).subgroupOf Q).subtype) := by
    intro P Q hPQ f₁ f₂ hf h
    subst hPQ
    have : f₁ = f₂ := funext hf
    subst this
    exact h
  exact hIntEq _ _ hSupEq _ _ hFac hSub

/-- Binary version of `IsFreeGroup.algebraicClosure_iSup_of_coprodI_bijective`. -/
theorem algebraicClosure_sup_of_coprod_bijective [Group.FG G] {A₁ A₂ H₁ H₂ : Subgroup G}
    (hA : Function.Bijective (Monoid.Coprod.lift A₁.subtype A₂.subtype))
    (h₁ : H₁ ≤ A₁) (h₂ : H₂ ≤ A₂) :
    Subgroup.algebraicClosure (H₁ ⊔ H₂) =
      Subgroup.algebraicClosure H₁ ⊔ Subgroup.algebraicClosure H₂ := by
  have hI := Monoid.CoprodI.bijective_bool_of_coprod hA
  let H : Bool → Subgroup G := fun b ↦ if b then H₁ else H₂
  have hHA : ∀ b, H b ≤ (if b then A₁ else A₂) := fun b ↦ by cases b <;> assumption
  have hEq := algebraicClosure_iSup_of_coprodI_bijective hI H hHA
  have hsup1 : (⨆ b : Bool, H b) = H₁ ⊔ H₂ := by rw [iSup_bool_eq]; simp [H]
  have hsup2 : (⨆ b : Bool, Subgroup.algebraicClosure (H b)) =
      Subgroup.algebraicClosure H₁ ⊔ Subgroup.algebraicClosure H₂ := by
    rw [iSup_bool_eq]; simp [H]
  rwa [hsup1, hsup2] at hEq

/-- Binary internal free-product decomposition of `algebraicClosure (H₁ ⊔ H₂)`. -/
theorem bijective_coprod_algebraicClosure_sup [Group.FG G] {A₁ A₂ H₁ H₂ : Subgroup G}
    (hA : Function.Bijective (Monoid.Coprod.lift A₁.subtype A₂.subtype))
    (h₁ : H₁ ≤ A₁) (h₂ : H₂ ≤ A₂) :
    Function.Bijective (Monoid.Coprod.lift
      ((Subgroup.algebraicClosure H₁).subgroupOf (Subgroup.algebraicClosure (H₁ ⊔ H₂))).subtype
      ((Subgroup.algebraicClosure H₂).subgroupOf
        (Subgroup.algebraicClosure (H₁ ⊔ H₂))).subtype) := by
  have hI := Monoid.CoprodI.bijective_bool_of_coprod hA
  let H : Bool → Subgroup G := fun b ↦ if b then H₁ else H₂
  have hHA : ∀ b, H b ≤ (if b then A₁ else A₂) := fun b ↦ by cases b <;> assumption
  have hSub := bijective_coprodI_algebraicClosure_iSup hI H hHA
  have hSplit := Monoid.CoprodI.bijective_splitSingle hSub true
  have hsup1 : (⨆ b : Bool, H b) = H₁ ⊔ H₂ := by rw [iSup_bool_eq]; simp [H]
  have hRest : (⨆ j : {j : Bool // j ≠ true},
      (Subgroup.algebraicClosure (H j.val)).subgroupOf (Subgroup.algebraicClosure (⨆ k, H k))) =
      (Subgroup.algebraicClosure H₂).subgroupOf (Subgroup.algebraicClosure (⨆ k, H k)) := by
    refine le_antisymm ?_ ?_
    · refine iSup_le fun ⟨b, hb⟩ ↦ ?_
      cases b
      · simp [H]
      · exact (hb rfl).elim
    · have hle := le_iSup (fun j : {j : Bool // j ≠ true} ↦
        (Subgroup.algebraicClosure (H j.val)).subgroupOf (Subgroup.algebraicClosure (⨆ k, H k)))
        ⟨false, by decide⟩
      simpa only [H, Bool.false_eq_true, ↓reduceIte] using hle
  have h1 : (Subgroup.algebraicClosure (H true)).subgroupOf (Subgroup.algebraicClosure (⨆ k, H k)) =
      (Subgroup.algebraicClosure H₁).subgroupOf (Subgroup.algebraicClosure (⨆ k, H k)) := rfl
  have hPQ : Subgroup.algebraicClosure (⨆ k, H k) = Subgroup.algebraicClosure (H₁ ⊔ H₂) :=
    congrArg Subgroup.algebraicClosure hsup1
  have hTrans : ∀ (P Q : Subgroup G) (hPQ : P = Q) (K₁ K₂ : Subgroup G),
      Function.Bijective
        (Monoid.Coprod.lift (K₁.subgroupOf P).subtype (K₂.subgroupOf P).subtype) →
      Function.Bijective
        (Monoid.Coprod.lift (K₁.subgroupOf Q).subtype (K₂.subgroupOf Q).subtype) := by
    rintro P _ rfl K₁ K₂ h; exact h
  refine hTrans _ _ hPQ (Subgroup.algebraicClosure H₁) (Subgroup.algebraicClosure H₂) ?_
  have hRest' : ∀ (P : Subgroup G) (A B C D : Subgroup P), A = C → B = D →
      Function.Bijective (Monoid.Coprod.lift A.subtype B.subtype) →
      Function.Bijective (Monoid.Coprod.lift C.subtype D.subtype) := by
    intro _ _ _ _ _ hac hbd h; subst hac; subst hbd; exact h
  exact hRest' _ _ _ _ _ h1 hRest hSplit

/-- Every finite-index subgroup of a finitely generated free group is algebraic. -/
theorem isAlgebraicIn_of_finiteIndex [Group.FG G] {H : Subgroup G} [H.FiniteIndex] :
    H.IsAlgebraicIn := by
  intro A hA hHA
  have : A.FiniteIndex := Subgroup.finiteIndex_of_le hHA
  exact eq_top_of_isFreeFactor_of_finiteIndex hA

/-- Every nontrivial finitely generated normal subgroup of a finitely generated free group is
algebraic. -/
theorem isAlgebraicIn_of_fg_of_normal [Group.FG G] {H : Subgroup G} (hH : H.FG)
    (hN : H.Normal) (hne : H ≠ ⊥) : H.IsAlgebraicIn := by
  have : H.FiniteIndex := finiteIndex_of_fg_of_normal hH hN hne
  exact isAlgebraicIn_of_finiteIndex

/-- Positive and negative witnesses in `FreeGroup Bool`: `FreeGroup.evenLengthSubgroup Bool` is
algebraic and not a free factor. -/
theorem evenLengthSubgroup_bool_algebraic_not_freeFactor :
    (FreeGroup.evenLengthSubgroup Bool).IsAlgebraicIn ∧
      ¬ Group.IsFreeFactor (FreeGroup Bool) (FreeGroup.evenLengthSubgroup Bool) := by
  have halg : (FreeGroup.evenLengthSubgroup Bool).IsAlgebraicIn := isAlgebraicIn_of_finiteIndex
  refine ⟨halg, fun hff ↦ ?_⟩
  have htop : FreeGroup.evenLengthSubgroup Bool = ⊤ :=
    eq_top_of_isFreeFactor_of_finiteIndex hff
  have hidx : (FreeGroup.evenLengthSubgroup Bool).index = 2 := FreeGroup.index_evenLengthSubgroup
  rw [htop, Subgroup.index_top] at hidx
  exact absurd hidx (by decide)

end AlgebraicClosureFreeGroup

end IsFreeGroup

end
