module

public import PaperLib.Analysis.Normed.L1Predual.FreudenthalLProj
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Order.Zorn

/-!
# Stone Space Representation of a Dedekind-Complete Dual AM-Space

Given a Dedekind-complete AM-space `A : DualAMSpace E` on `StrongDual ℝ E`, this file constructs
the Stone space `A.StoneSpace : Type u` of Boolean homomorphisms `A.Comp → Bool`, equips it with
its compact Hausdorff totally disconnected topology and basis of clopen sets `A.clopen p`, proves
nonemptiness of `A.clopen p` for every nonzero component `p` via Zorn's lemma, and constructs the
order-preserving Kakutani linear isometry equivalence
`A.kakutaniEquiv : StrongDual ℝ E ≃ₗᵢ[ℝ] C(A.StoneSpace, ℝ)`.

## References

- S. Kakutani, *Concrete representation of abstract $(M)$-spaces*, Ann. of Math. **42** (1941),
  994–1024.
- J. Lindenstrauss, *Extension of compact operators*, Mem. Amer. Math. Soc. **48** (1964).
- H. E. Lacey, *The Isometric Theory of Classical Banach Spaces*, Grundlehren **208**,
  Springer, 1974.
* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology
open Set Metric Filter

namespace PaperLib.Analysis.Normed.L1Predual

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

section StoneSpaceDef

variable (A : DualAMSpace E)

/-- The Stone space of the Boolean algebra `A.Comp` of components of `A.unit`, realized as a
closed subspace of the compact Hausdorff product space `A.Comp → Bool`. -/
@[expose] def DualAMSpace.StoneSpace : Type u :=
  { φ : A.Comp → Bool //
    φ A.compZero = false ∧
    φ A.compUnit = true ∧
    (∀ p q : A.Comp, φ (A.compInf p q) = (φ p && φ q)) ∧
    (∀ p : A.Comp, φ (A.compCompl p) = !(φ p)) }

instance : TopologicalSpace A.StoneSpace :=
  instTopologicalSpaceSubtype

private lemma stoneSpace_isClosed :
    IsClosed { φ : A.Comp → Bool |
      φ A.compZero = false ∧
      φ A.compUnit = true ∧
      (∀ p q : A.Comp, φ (A.compInf p q) = (φ p && φ q)) ∧
      (∀ p : A.Comp, φ (A.compCompl p) = !(φ p)) } := by
  have h1 : IsClosed { φ : A.Comp → Bool | φ A.compZero = false } :=
    isClosed_eq (continuous_apply A.compZero) continuous_const
  have h2 : IsClosed { φ : A.Comp → Bool | φ A.compUnit = true } :=
    isClosed_eq (continuous_apply A.compUnit) continuous_const
  have h3 : IsClosed { φ : A.Comp → Bool | ∀ p q : A.Comp, φ (A.compInf p q) = (φ p && φ q) } := by
    have heq : { φ : A.Comp → Bool | ∀ p q : A.Comp, φ (A.compInf p q) = (φ p && φ q) } =
        ⋂ p : A.Comp, ⋂ q : A.Comp, { φ | φ (A.compInf p q) = (φ p && φ q) } := by
      ext φ; simp
    rw [heq]
    refine isClosed_iInter fun p ↦ isClosed_iInter fun q ↦ ?_
    have hcont : Continuous (fun φ : A.Comp → Bool ↦ (φ p && φ q)) :=
      Continuous.comp (g := fun b : Bool × Bool ↦ b.1 && b.2)
        (f := fun φ : A.Comp → Bool ↦ (φ p, φ q))
        continuous_of_discreteTopology ((continuous_apply p).prodMk (continuous_apply q))
    exact isClosed_eq (continuous_apply (A.compInf p q)) hcont
  have h4 : IsClosed { φ : A.Comp → Bool | ∀ p : A.Comp, φ (A.compCompl p) = !(φ p) } := by
    have heq : { φ : A.Comp → Bool | ∀ p : A.Comp, φ (A.compCompl p) = !(φ p) } =
        ⋂ p : A.Comp, { φ | φ (A.compCompl p) = !(φ p) } := by
      ext φ; simp
    rw [heq]
    refine isClosed_iInter fun p ↦ ?_
    exact isClosed_eq (continuous_apply (A.compCompl p))
      (continuous_of_discreteTopology.comp (continuous_apply p))
  exact ((h1.inter h2).inter h3).inter h4 |> fun h ↦ by
    convert h using 1
    ext φ; simp [and_assoc]

instance : CompactSpace A.StoneSpace :=
  isCompact_iff_compactSpace.mp (stoneSpace_isClosed A).isCompact

instance : T2Space A.StoneSpace :=
  inferInstanceAs (T2Space { φ : A.Comp → Bool //
    φ A.compZero = false ∧
    φ A.compUnit = true ∧
    (∀ p q : A.Comp, φ (A.compInf p q) = (φ p && φ q)) ∧
    (∀ p : A.Comp, φ (A.compCompl p) = !(φ p)) })

instance : LocallyCompactSpace A.StoneSpace :=
  WeaklyLocallyCompactSpace.locallyCompactSpace

/-- The canonical clopen subset of `A.StoneSpace` associated to a component `p : A.Comp`. -/
@[expose] def DualAMSpace.clopen (p : A.Comp) : Set A.StoneSpace :=
  { φ | φ.val p = true }

lemma DualAMSpace.isClopen_clopen (p : A.Comp) : IsClopen (A.clopen p) := by
  have hcont : Continuous (fun φ : A.StoneSpace ↦ φ.val p) :=
    (continuous_apply p).comp continuous_subtypeVal
  have heq : A.clopen p = (fun φ : A.StoneSpace ↦ φ.val p) ⁻¹' {true} := rfl
  rw [heq]
  exact (isClopen_discrete {true}).preimage hcont

lemma DualAMSpace.isOpen_clopen (p : A.Comp) : IsOpen (A.clopen p) :=
  (A.isClopen_clopen p).isOpen

lemma DualAMSpace.isClosed_clopen (p : A.Comp) : IsClosed (A.clopen p) :=
  (A.isClopen_clopen p).isClosed

@[simp]
lemma DualAMSpace.clopen_zero : A.clopen A.compZero = ∅ := by
  ext φ
  simp [DualAMSpace.clopen, φ.property.1]

@[simp]
lemma DualAMSpace.clopen_unit : A.clopen A.compUnit = univ := by
  ext φ
  simp [DualAMSpace.clopen, φ.property.2.1]

lemma DualAMSpace.clopen_inf (p q : A.Comp) :
    A.clopen (A.compInf p q) = A.clopen p ∩ A.clopen q := by
  ext φ
  simp [DualAMSpace.clopen, φ.property.2.2.1]

lemma DualAMSpace.clopen_compl (p : A.Comp) : A.clopen (A.compCompl p) = (A.clopen p)ᶜ := by
  ext φ
  simp [DualAMSpace.clopen, φ.property.2.2.2]

lemma DualAMSpace.clopen_sup (p q : A.Comp) :
    A.clopen (A.compSup p q) = A.clopen p ∪ A.clopen q := by
  have hdeMorgan : A.compSup p q = A.compCompl (A.compInf (A.compCompl p) (A.compCompl q)) := by
    apply Subtype.ext
    change A.sup p.val q.val = A.unit - A.inf (A.unit - p.val) (A.unit - q.val)
    rw [sub_eq_add_neg, A.neg_inf, ← A.add_sup]
    have h1 : A.unit + -(A.unit - p.val) = p.val := by module
    have h2 : A.unit + -(A.unit - q.val) = q.val := by module
    rw [h1, h2]
  rw [hdeMorgan, A.clopen_compl, A.clopen_inf, A.clopen_compl, A.clopen_compl, compl_inter,
    compl_compl, compl_compl]

lemma DualAMSpace.stoneSpace_apply_sup (φ : A.StoneSpace) (p q : A.Comp) :
    φ.val (A.compSup p q) = (φ.val p || φ.val q) := by
  have h := Set.ext_iff.mp (A.clopen_sup p q) φ
  simp only [DualAMSpace.clopen, mem_ofPred_eq, mem_union] at h
  cases hp : φ.val p <;> cases hq : φ.val q <;> simp_all

lemma DualAMSpace.stoneSpace_mono (φ : A.StoneSpace) {p q : A.Comp} (hpq : A.le p.val q.val)
    (hp : φ.val p = true) : φ.val q = true := by
  have hinf : A.compInf p q = p := Subtype.ext (A.inf_eq_left hpq)
  have h := φ.property.2.2.1 p q
  rw [hinf, hp] at h
  cases hq : φ.val q
  · rw [hq] at h; cases h
  · rfl

/-- Every open neighborhood of `φ ∈ A.StoneSpace` contains a canonical clopen set `A.clopen p`
containing `φ`. -/
lemma DualAMSpace.exists_clopen_subset_of_isOpen {U : Set A.StoneSpace} (hU : IsOpen U)
    {φ : A.StoneSpace} (hφ : φ ∈ U) :
    ∃ p : A.Comp, φ ∈ A.clopen p ∧ A.clopen p ⊆ U := by
  obtain ⟨V, hVopen, rfl⟩ := isOpen_induced_iff.mp hU
  rw [isOpen_pi_iff] at hVopen
  obtain ⟨I, u, hu_open, hIu⟩ := hVopen φ.val hφ
  classical
  let q (p : A.Comp) : A.Comp := if φ.val p = true then p else A.compCompl p
  have hex_r : ∀ (s : Finset A.Comp),
      ∃ r : A.Comp, ∀ ψ : A.StoneSpace, ψ ∈ A.clopen r ↔ ∀ p ∈ s, ψ ∈ A.clopen (q p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨A.compUnit, fun ψ ↦ by simp [A.clopen_unit]⟩
    | @insert a t _ ih =>
      obtain ⟨r, hr⟩ := ih
      refine ⟨A.compInf (q a) r, fun ψ ↦ ?_⟩
      rw [A.clopen_inf, mem_inter_iff, hr]
      simp [Finset.mem_insert]
  obtain ⟨r, hr_mem⟩ := hex_r I
  refine ⟨r, (hr_mem φ).mpr fun p _ ↦ ?_, fun ψ hψ ↦ ?_⟩
  · dsimp only [q]
    split_ifs with h
    · exact h
    · simp only [DualAMSpace.clopen, mem_ofPred_eq, φ.property.2.2.2]
      cases hval : φ.val p
      · rfl
      · exact (h hval).elim
  · refine hIu ?_
    intro p hpI
    have hψp := (hr_mem ψ).mp hψ p hpI
    have heq : ψ.val p = φ.val p := by
      dsimp only [q] at hψp
      split_ifs at hψp with h
      · exact hψp.trans h.symm
      · simp only [DualAMSpace.clopen, mem_ofPred_eq, ψ.property.2.2.2] at hψp
        cases hφv : φ.val p
        · cases hψv : ψ.val p <;> simp_all
        · exact (h hφv).elim
    rw [heq]
    exact (hu_open p hpI).2

/-- **Stone ultrafilter nonemptiness**: every nonzero component `p : A.Comp` has a nonempty clopen
set `A.clopen p` in `A.StoneSpace`. -/
lemma DualAMSpace.clopen_nonempty {p : A.Comp} (hp : p.val ≠ 0) : (A.clopen p).Nonempty := by
  let IsProperFilter (F : Set A.Comp) : Prop :=
    A.compZero ∉ F ∧ p ∈ F ∧
    (∀ q r : A.Comp, q ∈ F → A.le q.val r.val → r ∈ F) ∧
    (∀ q r : A.Comp, q ∈ F → r ∈ F → A.compInf q r ∈ F)
  let F₀ : Set A.Comp := { q | A.le p.val q.val }
  have hF₀ : IsProperFilter F₀ := by
    refine ⟨fun h ↦ hp (A.le_antisymm h p.property.1), A.le_refl p.val,
      fun q r hq hqr ↦ A.le_trans hq hqr, fun q r hq hr ↦ A.le_inf hq hr⟩
  have hchain : ∀ c ⊆ { F | IsProperFilter F }, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ ub ∈ { F | IsProperFilter F }, ∀ F ∈ c, F ⊆ ub := by
    intro c hc hch ⟨F₁, hF₁⟩
    refine ⟨⋃₀ c, ⟨?_, ?_, ?_, ?_⟩, fun F hF ↦ subset_sUnion_of_mem hF⟩
    · rintro ⟨F, hFc, h0F⟩
      exact (hc hFc).1 h0F
    · exact mem_sUnion.mpr ⟨F₁, hF₁, (hc hF₁).2.1⟩
    · rintro q r ⟨F, hFc, hqF⟩ hqr
      exact mem_sUnion.mpr ⟨F, hFc, (hc hFc).2.2.1 q r hqF hqr⟩
    · rintro q r ⟨Fq, hFqc, hqF⟩ ⟨Fr, hFrc, hrF⟩
      rcases hch.total hFqc hFrc with hqr | hrq
      · exact mem_sUnion.mpr ⟨Fr, hFrc, (hc hFrc).2.2.2 q r (hqr hqF) hrF⟩
      · exact mem_sUnion.mpr ⟨Fq, hFqc, (hc hFqc).2.2.2 q r hqF (hrq hrF)⟩
  obtain ⟨U, hF₀U, hUmax⟩ := zorn_subset_nonempty { F | IsProperFilter F } hchain F₀ hF₀
  have hU : IsProperFilter U := hUmax.prop
  have hU_unit : A.compUnit ∈ U := hU.2.2.1 p A.compUnit hU.2.1 p.property.2.1
  have hU_total : ∀ q : A.Comp, q ∈ U ∨ A.compCompl q ∈ U := by
    intro q
    by_contra hneither
    push Not at hneither
    have hkill : ∀ r : A.Comp, r ∉ U → ∃ s ∈ U, A.compInf r s = A.compZero := by
      intro r hrU
      by_contra hno
      push Not at hno
      let U' : Set A.Comp := { t | ∃ s ∈ U, A.le (A.compInf r s).val t.val }
      have hU_sub : U ⊆ U' := fun s hs ↦ ⟨s, hs, A.inf_le_right r.val s.val⟩
      have hr_mem : r ∈ U' := ⟨A.compUnit, hU_unit, A.inf_le_left r.val A.unit⟩
      have hU'_prop : IsProperFilter U' := by
        refine ⟨?_, hU_sub hU.2.1, ?_, ?_⟩
        · rintro ⟨s, hsU, hle0⟩
          exact hno s hsU (Subtype.ext (A.le_antisymm hle0 (A.compInf r s).property.1))
        · rintro a b ⟨s, hsU, hsa⟩ hab
          exact ⟨s, hsU, A.le_trans hsa hab⟩
        · rintro a b ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩
          refine ⟨A.compInf s₁ s₂, hU.2.2.2 s₁ s₂ hs₁ hs₂, ?_⟩
          refine A.le_inf ?_ ?_
          · exact A.le_trans (A.inf_mono (A.le_refl r.val) (A.inf_le_left s₁.val s₂.val)) h1
          · exact A.le_trans (A.inf_mono (A.le_refl r.val) (A.inf_le_right s₁.val s₂.val)) h2
      have heq : U = U' := hUmax.eq_of_subset hU'_prop hU_sub
      exact hrU (heq ▸ hr_mem)
    obtain ⟨s₁, hs₁U, hqs₁⟩ := hkill q hneither.1
    obtain ⟨s₂, hs₂U, hqs₂⟩ := hkill (A.compCompl q) hneither.2
    let s := A.compInf s₁ s₂
    have hsU : s ∈ U := hU.2.2.2 s₁ s₂ hs₁U hs₂U
    have hs0 : s = A.compZero := by
      apply Subtype.ext
      change s.val = 0
      have h1 : A.inf s.val q.val = 0 := by
        refine A.le_antisymm ?_ (A.le_inf s.property.1 q.property.1)
        have hle := A.inf_mono (A.inf_le_left s₁.val s₂.val) (A.le_refl q.val)
        rw [A.inf_comm s₁.val q.val] at hle
        have hqs₁' : A.inf q.val s₁.val = 0 := congrArg Subtype.val hqs₁
        exact A.le_trans hle (by rw [hqs₁']; exact A.le_refl 0)
      have h2 : A.inf s.val (A.unit - q.val) = 0 := by
        refine A.le_antisymm ?_ (A.le_inf s.property.1 (A.compCompl q).property.1)
        have hle := A.inf_mono (A.inf_le_right s₁.val s₂.val) (A.le_refl (A.unit - q.val))
        rw [A.inf_comm s₂.val (A.unit - q.val)] at hle
        have hqs₂' : A.inf (A.unit - q.val) s₂.val = 0 := congrArg Subtype.val hqs₂
        exact A.le_trans hle (by rw [hqs₂']; exact A.le_refl 0)
      have hsup_q : A.sup q.val (A.unit - q.val) = A.unit := by
        have h := A.sup_add_inf q.val (A.unit - q.val)
        rw [q.property.2.2, add_zero, add_sub_cancel] at h
        exact h
      calc s.val = A.inf s.val A.unit := (A.inf_eq_left s.property.2.1).symm
        _ = A.inf s.val (A.sup q.val (A.unit - q.val)) := by rw [hsup_q]
        _ = A.sup (A.inf s.val q.val) (A.inf s.val (A.unit - q.val)) := A.inf_sup_distrib _ _ _
        _ = A.sup 0 0 := by rw [h1, h2]
        _ = 0 := A.sup_self 0
    exact hU.1 (hs0 ▸ hsU)
  classical
  let φ : A.Comp → Bool := fun q ↦ decide (q ∈ U)
  have hφ0 : φ A.compZero = false := by simp [φ, hU.1]
  have hφ1 : φ A.compUnit = true := by simp [φ, hU_unit]
  have hφinf : ∀ q r : A.Comp, φ (A.compInf q r) = (φ q && φ r) := by
    intro q r
    simp only [φ]
    by_cases hq : q ∈ U <;> by_cases hr : r ∈ U
    · simp [hq, hr, hU.2.2.2 q r hq hr]
    · simp only [hq, hr, decide_true, decide_false, Bool.and_false, decide_eq_false_iff_not]
      intro hqr; exact hr (hU.2.2.1 _ _ hqr (A.inf_le_right q.val r.val))
    · simp only [hq, hr, decide_false, decide_true, Bool.false_and, decide_eq_false_iff_not]
      intro hqr; exact hq (hU.2.2.1 _ _ hqr (A.inf_le_left q.val r.val))
    · simp only [hq, hr, decide_false, Bool.false_and, decide_eq_false_iff_not]
      intro hqr; exact hq (hU.2.2.1 _ _ hqr (A.inf_le_left q.val r.val))
  have hφcompl : ∀ q : A.Comp, φ (A.compCompl q) = !(φ q) := by
    intro q
    simp only [φ]
    by_cases hq : q ∈ U
    · simp only [hq, decide_true, Bool.not_true, decide_eq_false_iff_not]
      intro hqc
      have h0 : A.compInf q (A.compCompl q) ∈ U := hU.2.2.2 q (A.compCompl q) hq hqc
      have heq : A.compInf q (A.compCompl q) = A.compZero := Subtype.ext q.property.2.2
      exact hU.1 (heq ▸ h0)
    · have hqc : A.compCompl q ∈ U := (hU_total q).resolve_left hq
      simp [hq, hqc]
  exact ⟨⟨φ, hφ0, hφ1, hφinf, hφcompl⟩, by change decide (p ∈ U) = true; simp [hU.2.1]⟩

end StoneSpaceDef

section KakutaniRepresentation

variable (A : DualAMSpace E)

private lemma smul_comp_le_iff {p : A.Comp} (hp : p.val ≠ 0) {s t : ℝ} :
    A.le (s • p.val) (t • p.val) ↔ s ≤ t := by
  constructor
  · intro h
    by_contra hgt
    push Not at hgt
    have hpos : 0 < s - t := sub_pos.mpr hgt
    have h1 : A.le 0 ((t - s) • p.val) := by
      have := A.le_iff_sub_nonneg.mp h
      rwa [← sub_smul] at this
    have h2 : A.le ((s - t) • p.val) 0 := by
      have := A.le_neg h1
      simpa only [neg_zero, ← neg_smul, neg_sub] using this
    have h3 : A.le 0 ((s - t) • p.val) := by
      simpa only [smul_zero] using A.le_smul hpos.le p.property.1
    have h0 : (s - t) • p.val = 0 := A.le_antisymm h2 h3
    exact hp ((smul_eq_zero.mp h0).resolve_left hpos.ne')
  · intro h
    rw [A.le_iff_sub_nonneg, ← sub_smul]
    simpa only [smul_zero] using A.le_smul (sub_nonneg.mpr h) p.property.1

private noncomputable def stoneVal (φ : A.StoneSpace) (u : StrongDual ℝ E) : ℝ :=
  sSup { t : ℝ | ∃ p : A.Comp, φ.val p = true ∧ A.le (t • p.val) (A.mProj p u) }

private lemma stoneVal_nonempty (φ : A.StoneSpace) (u : StrongDual ℝ E) :
    { t : ℝ | ∃ p : A.Comp, φ.val p = true ∧ A.le (t • p.val) (A.mProj p u) }.Nonempty := by
  refine ⟨-‖u‖, A.compUnit, φ.property.2.1, ?_⟩
  rw [A.mProj_unit_comp]
  exact ((A.norm_le_iff u (norm_nonneg u)).mp le_rfl).1

private lemma stoneVal_bddAbove (φ : A.StoneSpace) (u : StrongDual ℝ E) :
    BddAbove { t : ℝ | ∃ p : A.Comp, φ.val p = true ∧ A.le (t • p.val) (A.mProj p u) } := by
  refine ⟨‖u‖, ?_⟩
  rintro t ⟨p, hφp, hle⟩
  have hp_ne : p.val ≠ 0 := by
    intro h0
    have hp0 : p = A.compZero := Subtype.ext h0
    rw [hp0, φ.property.1] at hφp
    cases hφp
  have hub : A.le (A.mProj p u) (‖u‖ • p.val) := by
    have h1 := A.mProj_mono p ((A.norm_le_iff u (norm_nonneg u)).mp le_rfl).2
    rwa [map_smul, A.mProj_unit] at h1
  exact (smul_comp_le_iff A hp_ne).mp (A.le_trans hle hub)

private lemma stoneVal_lipschitz (φ : A.StoneSpace) (u v : StrongDual ℝ E) :
    |stoneVal A φ u - stoneVal A φ v| ≤ ‖u - v‖ := by
  have hone : ∀ u v : StrongDual ℝ E, stoneVal A φ u - stoneVal A φ v ≤ ‖u - v‖ := by
    intro u v
    have hle : stoneVal A φ u ≤ stoneVal A φ v + ‖u - v‖ := by
      refine csSup_le (stoneVal_nonempty A φ u) ?_
      rintro t ⟨p, hφp, htp⟩
      have hsub : t - ‖u - v‖ ≤ stoneVal A φ v := by
        refine le_csSup (stoneVal_bddAbove A φ v) ⟨p, hφp, ?_⟩
        have huv : A.le (u - v) (‖u - v‖ • A.unit) :=
          ((A.norm_le_iff (u - v) (norm_nonneg _)).mp le_rfl).2
        have hmuv : A.le (A.mProj p u - A.mProj p v) (‖u - v‖ • p.val) := by
          have := A.mProj_mono p huv
          rwa [map_sub, map_smul, A.mProj_unit] at this
        have h1 := A.le_add_right hmuv (A.mProj p v - ‖u - v‖ • p.val)
        have heq1 : (A.mProj p u - A.mProj p v) + (A.mProj p v - ‖u - v‖ • p.val) =
            A.mProj p u - ‖u - v‖ • p.val := by module
        have heq2 : ‖u - v‖ • p.val + (A.mProj p v - ‖u - v‖ • p.val) = A.mProj p v := by module
        rw [heq1, heq2] at h1
        have h2 : A.le ((t - ‖u - v‖) • p.val) (A.mProj p u - ‖u - v‖ • p.val) := by
          rw [sub_smul]
          exact A.le_add_right htp (-(‖u - v‖ • p.val))
        exact A.le_trans h2 h1
      linarith
    linarith
  rw [abs_sub_le_iff]
  exact ⟨hone u v, by rw [norm_sub_rev]; exact hone v u⟩

private lemma stoneVal_zero (φ : A.StoneSpace) : stoneVal A φ 0 = 0 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (stoneVal_nonempty A φ 0) ?_
    rintro t ⟨p, hφp, hle⟩
    rw [map_zero] at hle
    have hp_ne : p.val ≠ 0 := by
      intro h0; have : p = A.compZero := Subtype.ext h0; rw [this, φ.property.1] at hφp; cases hφp
    have h0 : A.le (t • p.val) ((0 : ℝ) • p.val) := by simpa only [zero_smul] using hle
    exact (smul_comp_le_iff A hp_ne).mp h0
  · refine le_csSup (stoneVal_bddAbove A φ 0) ⟨A.compUnit, φ.property.2.1, ?_⟩
    rw [zero_smul, map_zero]; exact A.le_refl 0

private lemma stoneVal_mProj (φ : A.StoneSpace) (q : A.Comp) (u : StrongDual ℝ E) :
    stoneVal A φ (A.mProj q u) = if φ.val q = true then stoneVal A φ u else 0 := by
  split_ifs with hφq
  · refine le_antisymm ?_ ?_
    · refine csSup_le (stoneVal_nonempty A φ (A.mProj q u)) ?_
      rintro t ⟨p, hφp, hle⟩
      refine le_csSup (stoneVal_bddAbove A φ u) ⟨A.compInf p q, ?_, ?_⟩
      · rw [φ.property.2.2.1, hφp, hφq]; rfl
      · have h1 := A.mProj_mono q hle
        rw [map_smul, A.mProj_apply_comp, A.mProj_comp, A.mProj_comp] at h1
        have hinf1 : A.compInf q p = A.compInf p q := Subtype.ext (A.inf_comm q.val p.val)
        have hinf2 : A.compInf (A.compInf q p) q = A.compInf p q := by
          apply Subtype.ext
          change A.inf (A.inf q.val p.val) q.val = A.inf p.val q.val
          rw [A.inf_comm q.val p.val, A.inf_assoc, A.inf_self]
        rw [hinf2] at h1
        rwa [A.inf_comm q.val p.val] at h1
    · refine csSup_le (stoneVal_nonempty A φ u) ?_
      rintro t ⟨p, hφp, hle⟩
      refine le_csSup (stoneVal_bddAbove A φ (A.mProj q u)) ⟨A.compInf p q, ?_, ?_⟩
      · rw [φ.property.2.2.1, hφp, hφq]; rfl
      · have h1 := A.mProj_mono q hle
        rw [map_smul, A.mProj_apply_comp, A.mProj_comp] at h1
        have hinf1 : A.compInf q p = A.compInf p q := Subtype.ext (A.inf_comm q.val p.val)
        have hinf2 : A.compInf (A.compInf p q) q = A.compInf p q := by
          apply Subtype.ext
          change A.inf (A.inf p.val q.val) q.val = A.inf p.val q.val
          rw [A.inf_assoc, A.inf_self]
        rw [A.mProj_comp, hinf2, ← hinf1]
        exact h1
  · have hφqc : φ.val (A.compCompl q) = true := by
      rw [φ.property.2.2.2]
      cases hval : φ.val q
      · rfl
      · exact (hφq hval).elim
    refine le_antisymm ?_ ?_
    · refine csSup_le (stoneVal_nonempty A φ (A.mProj q u)) ?_
      rintro t ⟨p, hφp, hle⟩
      let r := A.compInf p (A.compCompl q)
      have hφr : φ.val r = true := by rw [φ.property.2.2.1, hφp, hφqc]; rfl
      have hr_ne : r.val ≠ 0 := by
        intro h0; have : r = A.compZero := Subtype.ext h0; rw [this, φ.property.1] at hφr; cases hφr
      have h1 := A.mProj_mono (A.compCompl q) hle
      rw [map_smul, A.mProj_apply_comp, A.mProj_comp, A.mProj_comp] at h1
      have hzero : A.compInf (A.compInf (A.compCompl q) p) q = A.compZero := by
        apply Subtype.ext
        change A.inf (A.inf (A.unit - q.val) p.val) q.val = 0
        rw [A.inf_comm (A.unit - q.val) p.val, A.inf_assoc,
          A.inf_comm (A.unit - q.val) q.val, q.property.2.2]
        exact A.inf_eq_right p.property.1
      rw [hzero, A.mProj_zero] at h1
      have h1' : A.le (t • r.val) ((0 : ℝ) • r.val) := by
        rw [zero_smul]
        change A.le (t • A.inf p.val (A.unit - q.val)) 0
        rwa [A.inf_comm]
      exact (smul_comp_le_iff A hr_ne).mp h1'
    · refine le_csSup (stoneVal_bddAbove A φ (A.mProj q u)) ⟨A.compCompl q, hφqc, ?_⟩
      rw [zero_smul, A.mProj_of_disjoint (by rw [A.inf_comm]; exact q.property.2.2)]
      exact A.le_refl 0

private lemma stoneVal_smul_comp (φ : A.StoneSpace) (c : ℝ) (p : A.Comp) :
    stoneVal A φ (c • p.val) = if φ.val p = true then c else 0 := by
  have hm : A.mProj p (c • p.val) = c • p.val := by
    rw [map_smul, A.mProj_apply_comp, A.inf_self]
  by_cases hφp : φ.val p = true
  · simp only [hφp, ↓reduceIte]
    refine le_antisymm ?_ ?_
    · refine csSup_le (stoneVal_nonempty A φ (c • p.val)) ?_
      rintro t ⟨q, hφq, hle⟩
      let r := A.compInf q p
      have hφr : φ.val r = true := by rw [φ.property.2.2.1, hφq, hφp]; rfl
      have hr_ne : r.val ≠ 0 := by
        intro h0; have : r = A.compZero := Subtype.ext h0; rw [this, φ.property.1] at hφr; cases hφr
      have h1 := A.mProj_mono p hle
      rw [map_smul, A.mProj_apply_comp, map_smul, map_smul, A.mProj_comp, A.mProj_apply_comp] at h1
      have hinf1 : A.inf p.val q.val = r.val := A.inf_comm p.val q.val
      have hinf2 : A.inf (A.compInf p q).val p.val = r.val := by
        change A.inf (A.inf p.val q.val) p.val = A.inf q.val p.val
        rw [A.inf_comm p.val q.val, A.inf_assoc, A.inf_self]
      rw [hinf1, hinf2] at h1
      exact (smul_comp_le_iff A hr_ne).mp h1
    · refine le_csSup (stoneVal_bddAbove A φ (c • p.val)) ⟨p, hφp, ?_⟩
      rw [hm]; exact A.le_refl _
  · rw [ite_eq_right (fun h ↦ (hφp h).elim), ← hm, stoneVal_mProj,
      ite_eq_right (fun h ↦ (hφp h).elim)]

private lemma exists_unique_of_disjoint_sum {n : ℕ} (d : Fin n → A.Comp)
    (hdisj : ∀ i j, i ≠ j → A.inf (d i).val (d j).val = 0)
    (hsum : ∑ i, (d i).val = A.unit) (φ : A.StoneSpace) :
    ∃! i : Fin n, φ.val (d i) = true := by
  have hsum_nonneg : ∀ (u : Finset (Fin n)), A.le 0 (∑ i ∈ u, (d i).val) := by
    intro u
    classical
    induction u using Finset.induction_on with
    | empty => simp
    | @insert c w hcw ihw =>
      rw [Finset.sum_insert hcw]
      simpa only [add_zero] using A.le_add (d c).property.1 ihw
  have hfold : ∀ (s : Finset (Fin n)),
      ∃ q : A.Comp, q.val = ∑ i ∈ s, (d i).val ∧
        (φ.val q = true ↔ ∃ i ∈ s, φ.val (d i) = true) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨A.compZero, by simp [DualAMSpace.compZero_val], by simp [φ.property.1]⟩
    | @insert a t hat ih =>
      obtain ⟨q, hq_val, hq_iff⟩ := ih
      have hdisj_aq : A.inf (d a).val q.val = 0 := by
        rw [hq_val]
        have haux : ∀ (u : Finset (Fin n)), a ∉ u → A.inf (d a).val (∑ i ∈ u, (d i).val) = 0 := by
          intro u hau
          induction u using Finset.induction_on with
          | empty => simp [A.inf_eq_right (d a).property.1]
          | @insert b v hbv ihv =>
            rw [Finset.sum_insert hbv]
            have hne : a ≠ b := fun h ↦ hau (h ▸ Finset.mem_insert_self b v)
            have hav : a ∉ v := fun h ↦ hau (Finset.mem_insert_of_mem h)
            have hv0 : A.le 0 (∑ i ∈ v, (d i).val) := hsum_nonneg v
            refine A.le_antisymm ?_
              (A.le_inf (d a).property.1
                (by simpa only [add_zero] using A.le_add (d b).property.1 hv0))
            rw [A.inf_comm]
            have hle := A.inf_add_le (d b).property.1 hv0 (d a).property.1
            rw [A.inf_comm (d b).val (d a).val, hdisj a b hne,
              A.inf_comm (∑ i ∈ v, (d i).val) (d a).val, ihv hav, add_zero] at hle
            exact hle
        exact haux t hat
      refine ⟨A.compSup (d a) q, ?_, ?_⟩
      · change A.sup (d a).val q.val = ∑ i ∈ insert a t, (d i).val
        rw [Finset.sum_insert hat, ← hq_val]
        have h := A.sup_add_inf (d a).val q.val
        rwa [hdisj_aq, add_zero] at h
      · rw [A.stoneSpace_apply_sup, Bool.or_eq_true, hq_iff]
        simp [Finset.mem_insert]
  obtain ⟨q, hq_val, hq_iff⟩ := hfold Finset.univ
  have hq_unit : q = A.compUnit := Subtype.ext (hq_val.trans hsum)
  have hex : ∃ i ∈ (Finset.univ : Finset (Fin n)), φ.val (d i) = true :=
    hq_iff.mp (by rw [hq_unit]; exact φ.property.2.1)
  obtain ⟨i, -, hi⟩ := hex
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  have h0 : A.compInf (d j) (d i) = A.compZero := Subtype.ext (hdisj j i hji)
  have htrue : φ.val (A.compInf (d j) (d i)) = true := by rw [φ.property.2.2.1, hj, hi]; rfl
  rw [h0, φ.property.1] at htrue
  cases htrue

private lemma stoneVal_disjoint_sum {n : ℕ} (c : Fin n → ℝ) (d : Fin n → A.Comp)
    (hdisj : ∀ i j, i ≠ j → A.inf (d i).val (d j).val = 0)
    (hsum : ∑ i, (d i).val = A.unit) (φ : A.StoneSpace) :
    stoneVal A φ (∑ i, c i • (d i).val) = ∑ i, if φ.val (d i) = true then c i else 0 := by
  obtain ⟨i₀, hi₀, huniq⟩ := exists_unique_of_disjoint_sum A d hdisj hsum φ
  have hm : A.mProj (d i₀) (∑ i, c i • (d i).val) = c i₀ • (d i₀).val := by
    rw [map_sum]
    rw [Finset.sum_eq_single i₀]
    · rw [map_smul, A.mProj_apply_comp, A.inf_self]
    · intro j _ hji
      rw [map_smul, A.mProj_apply_comp, hdisj i₀ j hji.symm, smul_zero]
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have h1 := stoneVal_mProj A φ (d i₀) (∑ i, c i • (d i).val)
  simp only [hi₀, ↓reduceIte, hm, stoneVal_smul_comp] at h1
  rw [← h1]
  rw [Finset.sum_eq_single i₀]
  · simp only [hi₀, ↓reduceIte]
  · intro j _ hji
    have hjf : φ.val (d j) ≠ true := fun h ↦ hji (huniq j h)
    exact ite_eq_right fun h ↦ (hjf h).elim
  · intro h; exact (h (Finset.mem_univ i₀)).elim

private lemma stoneVal_add (φ : A.StoneSpace) (u v : StrongDual ℝ E) :
    stoneVal A φ (u + v) = stoneVal A φ u + stoneVal A φ v := by
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  obtain ⟨n₁, c₁, d₁, hd₁, hs₁, hε₁⟩ := A.freudenthal u (by linarith : 0 < ε / 4)
  obtain ⟨n₂, c₂, d₂, hd₂, hs₂, hε₂⟩ := A.freudenthal v (by linarith : 0 < ε / 4)
  let eFin : Fin (n₁ * n₂) ≃ Fin n₁ × Fin n₂ := finProdFinEquiv.symm
  let d (k : Fin (n₁ * n₂)) : A.Comp := A.compInf (d₁ (eFin k).1) (d₂ (eFin k).2)
  have hd_disj : ∀ k₁ k₂, k₁ ≠ k₂ → A.inf (d k₁).val (d k₂).val = 0 := by
    intro k₁ k₂ hne
    have hpne : eFin k₁ ≠ eFin k₂ := fun h ↦ hne (eFin.injective h)
    refine A.le_antisymm ?_ (A.le_inf (d k₁).property.1 (d k₂).property.1)
    by_cases h1 : (eFin k₁).1 ≠ (eFin k₂).1
    · exact A.le_trans (A.inf_mono (A.inf_le_left _ _) (A.inf_le_left _ _))
        (by rw [hd₁ _ _ h1]; exact A.le_refl 0)
    · push Not at h1
      have h2 : (eFin k₁).2 ≠ (eFin k₂).2 := fun h ↦ hpne (Prod.ext h1 h)
      exact A.le_trans (A.inf_mono (A.inf_le_right _ _) (A.inf_le_right _ _))
        (by rw [hd₂ _ _ h2]; exact A.le_refl 0)
  have hsum_d : ∑ k : Fin (n₁ * n₂), (d k).val = A.unit := by
    have h1 : ∀ i : Fin n₁, ∑ j : Fin n₂, A.inf (d₁ i).val (d₂ j).val = (d₁ i).val := by
      intro i
      have := congrArg (A.mProj (d₁ i)) hs₂
      rw [map_sum, A.mProj_unit] at this
      simpa only [A.mProj_apply_comp] using this
    calc ∑ k : Fin (n₁ * n₂), (d k).val
      _ = ∑ p : Fin n₁ × Fin n₂, A.inf (d₁ p.1).val (d₂ p.2).val :=
        Fintype.sum_equiv eFin _ _ (fun _ ↦ rfl)
      _ = ∑ i : Fin n₁, ∑ j : Fin n₂, A.inf (d₁ i).val (d₂ j).val := Fintype.sum_prod_type _
      _ = ∑ i : Fin n₁, (d₁ i).val := Finset.sum_congr rfl fun i _ ↦ h1 i
      _ = A.unit := hs₁
  let u' := ∑ k, c₁ (eFin k).1 • (d k).val
  let v' := ∑ k, c₂ (eFin k).2 • (d k).val
  have hu'_eq : u' = ∑ i, c₁ i • (d₁ i).val := by
    have h1 : ∀ i : Fin n₁, ∑ j : Fin n₂, A.inf (d₁ i).val (d₂ j).val = (d₁ i).val := by
      intro i
      have := congrArg (A.mProj (d₁ i)) hs₂
      rw [map_sum, A.mProj_unit] at this
      simpa only [A.mProj_apply_comp] using this
    calc u' = ∑ p : Fin n₁ × Fin n₂, c₁ p.1 • A.inf (d₁ p.1).val (d₂ p.2).val :=
          Fintype.sum_equiv eFin _ _ (fun _ ↦ rfl)
      _ = ∑ i : Fin n₁, ∑ j : Fin n₂, c₁ i • A.inf (d₁ i).val (d₂ j).val := Fintype.sum_prod_type _
      _ = ∑ i : Fin n₁, c₁ i • ∑ j : Fin n₂, A.inf (d₁ i).val (d₂ j).val :=
          Finset.sum_congr rfl fun i _ ↦ (Finset.smul_sum).symm
      _ = ∑ i : Fin n₁, c₁ i • (d₁ i).val := Finset.sum_congr rfl fun i _ ↦ by rw [h1 i]
  have hv'_eq : v' = ∑ j, c₂ j • (d₂ j).val := by
    have h2 : ∀ j : Fin n₂, ∑ i : Fin n₁, A.inf (d₁ i).val (d₂ j).val = (d₂ j).val := by
      intro j
      have := congrArg (A.mProj (d₂ j)) hs₁
      rw [map_sum, A.mProj_unit] at this
      simpa only [A.mProj_apply_comp, A.inf_comm] using this
    calc v' = ∑ p : Fin n₁ × Fin n₂, c₂ p.2 • A.inf (d₁ p.1).val (d₂ p.2).val :=
          Fintype.sum_equiv eFin _ _ (fun _ ↦ rfl)
      _ = ∑ j : Fin n₂, ∑ i : Fin n₁, c₂ j • A.inf (d₁ i).val (d₂ j).val :=
          Fintype.sum_prod_type_right _
      _ = ∑ j : Fin n₂, c₂ j • ∑ i : Fin n₁, A.inf (d₁ i).val (d₂ j).val :=
          Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
      _ = ∑ j : Fin n₂, c₂ j • (d₂ j).val := Finset.sum_congr rfl fun j _ ↦ by rw [h2 j]
  have huv'_add : stoneVal A φ (u' + v') = stoneVal A φ u' + stoneVal A φ v' := by
    have hsum_uv : u' + v' = ∑ k, (c₁ (eFin k).1 + c₂ (eFin k).2) • (d k).val := by
      dsimp only [u', v']; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ (add_smul _ _ _).symm
    rw [hsum_uv, stoneVal_disjoint_sum A _ d hd_disj hsum_d,
      stoneVal_disjoint_sum A _ d hd_disj hsum_d,
      stoneVal_disjoint_sum A _ d hd_disj hsum_d, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs <;> ring
  have h1 : |stoneVal A φ (u + v) - stoneVal A φ (u' + v')| ≤ ε / 2 := by
    refine (stoneVal_lipschitz A φ (u + v) (u' + v')).trans ?_
    have heq : (u + v) - (u' + v') = (u - u') + (v - v') := by module
    rw [heq, hu'_eq, hv'_eq]
    exact (norm_add_le _ _).trans (by linarith)
  have h2 : |stoneVal A φ u - stoneVal A φ u'| ≤ ε / 4 := by
    refine (stoneVal_lipschitz A φ u u').trans ?_
    rw [hu'_eq]; exact hε₁
  have h3 : |stoneVal A φ v - stoneVal A φ v'| ≤ ε / 4 := by
    refine (stoneVal_lipschitz A φ v v').trans ?_
    rw [hv'_eq]; exact hε₂
  have hsplit : stoneVal A φ (u + v) - (stoneVal A φ u + stoneVal A φ v) =
      (stoneVal A φ (u + v) - stoneVal A φ (u' + v')) - (stoneVal A φ u - stoneVal A φ u') -
        (stoneVal A φ v - stoneVal A φ v') := by
    rw [huv'_add]; ring
  rw [hsplit]
  have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_sub a b, abs_sub (a - b) c]
  linarith [htri (stoneVal A φ (u + v) - stoneVal A φ (u' + v'))
    (stoneVal A φ u - stoneVal A φ u') (stoneVal A φ v - stoneVal A φ v')]

private lemma stoneVal_smul (φ : A.StoneSpace) (r : ℝ) (u : StrongDual ℝ E) :
    stoneVal A φ (r • u) = r * stoneVal A φ u := by
  refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * (|r| + 1))
  have hδpos : 0 < δ := div_pos hε (by positivity)
  obtain ⟨n, c, d, hd, hsum, hu'⟩ := A.freudenthal u hδpos
  let u' := ∑ i, c i • (d i).val
  have hru' : stoneVal A φ (r • u') = r * stoneVal A φ u' := by
    have hsm : r • u' = ∑ i, (r * c i) • (d i).val := by
      dsimp only [u']; rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (mul_smul _ _ _).symm
    rw [hsm, stoneVal_disjoint_sum A _ d hd hsum, stoneVal_disjoint_sum A _ d hd hsum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> ring
  have h1 : |stoneVal A φ (r • u) - stoneVal A φ (r • u')| ≤ |r| * δ := by
    refine (stoneVal_lipschitz A φ (r • u) (r • u')).trans ?_
    rw [← smul_sub, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hu' (abs_nonneg r)
  have h2 : |r * stoneVal A φ u - r * stoneVal A φ u'| ≤ |r| * δ := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left ((stoneVal_lipschitz A φ u u').trans hu') (abs_nonneg r)
  have hsplit : stoneVal A φ (r • u) - r * stoneVal A φ u =
      (stoneVal A φ (r • u) - stoneVal A φ (r • u')) -
        (r * stoneVal A φ u - r * stoneVal A φ u') := by
    rw [hru']; ring
  rw [hsplit]
  have hbound : 2 * (|r| * δ) ≤ ε := by
    dsimp only [δ]
    have hle : |r| ≤ |r| + 1 := by linarith
    calc 2 * (|r| * (ε / (2 * (|r| + 1))))
      _ ≤ 2 * ((|r| + 1) * (ε / (2 * (|r| + 1)))) := by gcongr
      _ = ε := by field_simp [show (|r| + 1 : ℝ) ≠ 0 by positivity]
  linarith [abs_sub (stoneVal A φ (r • u) - stoneVal A φ (r • u'))
    (r * stoneVal A φ u - r * stoneVal A φ u')]

private lemma stoneVal_continuous (u : StrongDual ℝ E) :
    Continuous (fun φ : A.StoneSpace ↦ stoneVal A φ u) := by
  rw [continuous_iff_continuousAt]
  intro φ
  rw [Metric.continuousAt_iff']
  intro ε hε
  obtain ⟨n, c, d, hd, hsum, hu'⟩ := A.freudenthal u (by linarith : 0 < ε / 3)
  let u' := ∑ i, c i • (d i).val
  obtain ⟨i₀, hi₀, _⟩ := exists_unique_of_disjoint_sum A d hd hsum φ
  refine Filter.mem_of_superset ((A.isOpen_clopen (d i₀)).mem_nhds hi₀) fun ψ hψ ↦ ?_
  have hval : ∀ χ : A.StoneSpace, χ.val (d i₀) = true → stoneVal A χ u' = c i₀ := by
    intro χ hχ
    have huniq := exists_unique_of_disjoint_sum A d hd hsum χ
    rw [stoneVal_disjoint_sum A c d hd hsum χ, Finset.sum_eq_single i₀]
    · exact ite_eq_left hχ
    · intro j _ hji
      have hjf : χ.val (d j) ≠ true := fun h ↦ hji (huniq.unique h hχ)
      exact ite_eq_right fun h ↦ (hjf h).elim
    · intro h; exact (h (Finset.mem_univ i₀)).elim
  have heq : stoneVal A ψ u' = stoneVal A φ u' := (hval ψ hψ).trans (hval φ hi₀).symm
  have h1 : |stoneVal A ψ u - stoneVal A ψ u'| ≤ ε / 3 :=
    (stoneVal_lipschitz A ψ u u').trans hu'
  have h2 : |stoneVal A φ u - stoneVal A φ u'| ≤ ε / 3 :=
    (stoneVal_lipschitz A φ u u').trans hu'
  change dist (stoneVal A ψ u) (stoneVal A φ u) < ε
  rw [Real.dist_eq]
  have hsplit : stoneVal A ψ u - stoneVal A φ u =
      (stoneVal A ψ u - stoneVal A ψ u') - (stoneVal A φ u - stoneVal A φ u') := by
    rw [heq]; ring
  rw [hsplit]
  linarith [abs_sub (stoneVal A ψ u - stoneVal A ψ u') (stoneVal A φ u - stoneVal A φ u')]

private noncomputable def kakutaniMap (u : StrongDual ℝ E) : C(A.StoneSpace, ℝ) :=
  ⟨fun φ ↦ stoneVal A φ u, stoneVal_continuous A u⟩

private lemma kakutaniMap_norm (u : StrongDual ℝ E) : ‖kakutaniMap A u‖ = ‖u‖ := by
  refine le_antisymm ?_ ?_
  · rw [ContinuousMap.norm_le _ (norm_nonneg u)]
    intro φ
    have h := stoneVal_lipschitz A φ u 0
    rw [stoneVal_zero, sub_zero, sub_zero] at h
    exact h
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨n, c, d, hd, hsum, hu'⟩ := A.freudenthal u (by linarith : 0 < ε / 2)
    let u' := ∑ i, c i • (d i).val
    have hu'_norm : ‖u'‖ ≤ ‖kakutaniMap A u'‖ := by
      have hbound : ∀ i : Fin n, A.le ((-‖kakutaniMap A u'‖) • (d i).val) (c i • (d i).val) ∧
          A.le (c i • (d i).val) (‖kakutaniMap A u'‖ • (d i).val) := by
        intro i
        by_cases hdi : (d i).val = 0
        · simp [hdi]
        · obtain ⟨φ, hφ⟩ := A.clopen_nonempty hdi
          have hφ' : φ.val (d i) = true := hφ
          have hval : stoneVal A φ u' = c i := by
            have huniq := exists_unique_of_disjoint_sum A d hd hsum φ
            rw [stoneVal_disjoint_sum A c d hd hsum φ, Finset.sum_eq_single i]
            · exact ite_eq_left hφ'
            · intro j _ hji
              have hjf : φ.val (d j) ≠ true := fun h ↦ hji (huniq.unique h hφ')
              exact ite_eq_right fun h ↦ (hjf h).elim
            · intro h; exact (h (Finset.mem_univ i)).elim
          have hle : |c i| ≤ ‖kakutaniMap A u'‖ := by
            rw [← hval, ← Real.norm_eq_abs]
            exact ContinuousMap.norm_coe_le_norm (kakutaniMap A u') φ
          rw [abs_le] at hle
          exact ⟨(smul_comp_le_iff A hdi).mpr hle.1, (smul_comp_le_iff A hdi).mpr hle.2⟩
      have hsum_le : ∀ (s : Finset (Fin n)) (f g : Fin n → StrongDual ℝ E),
          (∀ i ∈ s, A.le (f i) (g i)) → A.le (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
        intro s f g hfg
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat]
          exact A.le_add (hfg a (Finset.mem_insert_self a t))
            (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      rw [A.norm_le_iff u' (norm_nonneg _)]
      refine ⟨?_, ?_⟩
      · have h1 := hsum_le Finset.univ (fun i ↦ (-‖kakutaniMap A u'‖) • (d i).val)
          (fun i ↦ c i • (d i).val) (fun i _ ↦ (hbound i).1)
        rwa [← Finset.smul_sum, hsum] at h1
      · have h2 := hsum_le Finset.univ (fun i ↦ c i • (d i).val)
          (fun i ↦ ‖kakutaniMap A u'‖ • (d i).val) (fun i _ ↦ (hbound i).2)
        rwa [← Finset.smul_sum, hsum] at h2
    have hdiff : ‖kakutaniMap A u' - kakutaniMap A u‖ ≤ ε / 2 := by
      rw [ContinuousMap.norm_le _ (by positivity)]
      intro φ
      change |stoneVal A φ u' - stoneVal A φ u| ≤ ε / 2
      rw [abs_sub_comm]
      exact (stoneVal_lipschitz A φ u u').trans hu'
    have h1 : ‖u‖ ≤ ‖u'‖ + ‖u - u'‖ := by
      calc ‖u‖ = ‖u' + (u - u')‖ := by rw [add_sub_cancel]
        _ ≤ ‖u'‖ + ‖u - u'‖ := norm_add_le _ _
    have h2 : ‖kakutaniMap A u'‖ ≤ ‖kakutaniMap A u‖ + ‖kakutaniMap A u' - kakutaniMap A u‖ := by
      calc ‖kakutaniMap A u'‖ = ‖kakutaniMap A u + (kakutaniMap A u' - kakutaniMap A u)‖ := by
            rw [add_sub_cancel]
        _ ≤ ‖kakutaniMap A u‖ + ‖kakutaniMap A u' - kakutaniMap A u‖ := norm_add_le _ _
    linarith

private noncomputable def kakutaniLi : StrongDual ℝ E →ₗᵢ[ℝ] C(A.StoneSpace, ℝ) where
  toFun := kakutaniMap A
  map_add' u v := by ext φ; exact stoneVal_add A φ u v
  map_smul' r u := by ext φ; exact stoneVal_smul A φ r u
  norm_map' := kakutaniMap_norm A

private lemma kakutaniLi_surjective : Function.Surjective (kakutaniLi A) := by
  have hclosed : IsClosed (Set.range (kakutaniLi A)) :=
    (kakutaniLi A).isometry.isClosedEmbedding.isClosed_range
  have hdense : Dense (Set.range (kakutaniLi A)) := by
    rw [Metric.dense_iff]
    intro g ε hε
    have hopen : ∀ φ : A.StoneSpace, ∃ p : A.Comp,
        φ ∈ A.clopen p ∧ ∀ ψ ∈ A.clopen p, |g ψ - g φ| < ε := by
      intro φ
      have hU : IsOpen (g ⁻¹' ball (g φ) ε) :=
        isOpen_ball.preimage g.continuous
      obtain ⟨p, hφp, hpU⟩ := A.exists_clopen_subset_of_isOpen hU (mem_ball_self hε)
      exact ⟨p, hφp, fun ψ hψ ↦ by simpa only [mem_preimage, mem_ball, Real.dist_eq] using hpU hψ⟩
    choose pcomp hφp hpdist using hopen
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (fun φ : A.StoneSpace ↦ A.clopen (pcomp φ))
      (fun φ ↦ A.isOpen_clopen (pcomp φ)) (fun φ _ ↦ mem_iUnion.mpr ⟨φ, hφp φ⟩)
    let N := s.card
    let eFin : Fin N ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
    let φk (k : Fin N) : A.StoneSpace := (eFin k).val
    let pk (k : Fin N) : A.Comp := pcomp (φk k)
    let prevSup (k : ℕ) : A.Comp :=
      Nat.rec A.compZero (fun j acc ↦ if h : j < N then A.compSup acc (pk ⟨j, h⟩) else acc) k
    have hprev_clopen : ∀ k : ℕ, k ≤ N →
        A.clopen (prevSup k) = ⋃ (j : Fin N) (_ : j.val < k), A.clopen (pk j) := by
      intro k hk
      induction k with
      | zero => simp [prevSup, A.clopen_zero]
      | succ k ih =>
        have hklt : k < N := Nat.lt_of_succ_le hk
        dsimp only [prevSup]
        simp only [hklt, ↓reduceDIte]
        rw [A.clopen_sup, ih (Nat.le_of_succ_le hk)]
        ext ψ
        simp only [mem_union, mem_iUnion]
        constructor
        · rintro (⟨j, hj, hψ⟩ | hψ)
          · exact ⟨j, Nat.lt_succ_of_lt hj, hψ⟩
          · exact ⟨⟨k, hklt⟩, Nat.lt_succ_self k, hψ⟩
        · rintro ⟨j, hj, hψ⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | heq
          · exact Or.inl ⟨j, hlt, hψ⟩
          · right
            have hjeq : j = ⟨k, hklt⟩ := Fin.ext heq
            rwa [← hjeq]
    let qk (k : Fin N) : A.Comp := A.compInf (pk k) (A.compCompl (prevSup k.val))
    have hqk_clopen : ∀ k : Fin N,
        A.clopen (qk k) = A.clopen (pk k) \ ⋃ (j : Fin N) (_ : j.val < k.val), A.clopen (pk j) := by
      intro k
      dsimp only [qk]
      rw [A.clopen_inf, A.clopen_compl, hprev_clopen k.val k.isLt.le, sdiff_eq]
    have hqk_disj : ∀ i j : Fin N, i ≠ j → A.inf (qk i).val (qk j).val = 0 := by
      have haux : ∀ i j : Fin N, i.val < j.val → A.inf (qk i).val (qk j).val = 0 := by
        intro i j hij
        by_contra hne
        obtain ⟨ψ, hψ⟩ := A.clopen_nonempty (p := A.compInf (qk i) (qk j)) hne
        rw [A.clopen_inf, mem_inter_iff, hqk_clopen i, hqk_clopen j] at hψ
        exact hψ.2.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hij, hψ.1.1⟩⟩)
      intro i j hij
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · exact haux i j hlt
      · rw [A.inf_comm]; exact haux j i hgt
    have hqk_cover : ∀ ψ : A.StoneSpace, ∃ k : Fin N, ψ ∈ A.clopen (qk k) := by
      intro ψ
      have hex : ∃ k : Fin N, ψ ∈ A.clopen (pk k) := by
        have hmem := hs (mem_univ ψ)
        rw [mem_iUnion₂] at hmem
        obtain ⟨χ, hχs, hψχ⟩ := hmem
        refine ⟨eFin.symm ⟨χ, hχs⟩, ?_⟩
        simpa [pk, φk] using hψχ
      have hexN : ∃ k : ℕ, ∃ hk : k < N, ψ ∈ A.clopen (pk ⟨k, hk⟩) :=
        let ⟨k, hk⟩ := hex; ⟨k.val, k.isLt, hk⟩
      classical
      let m := Nat.find hexN
      obtain ⟨hm_lt, hψm⟩ := Nat.find_spec hexN
      refine ⟨⟨m, hm_lt⟩, ?_⟩
      rw [hqk_clopen]
      refine ⟨hψm, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro j hjm hψj
      exact Nat.find_min hexN hjm ⟨j.isLt, hψj⟩
    have hqk_sum : ∑ k : Fin N, (qk k).val = A.unit := by
      have hfold : ∀ (t : Finset (Fin N)),
          ∃ r : A.Comp, r.val = ∑ k ∈ t, (qk k).val ∧ A.clopen r = ⋃ k ∈ t, A.clopen (qk k) := by
        intro t
        classical
        induction t using Finset.induction_on with
        | empty => exact ⟨A.compZero, by simp [DualAMSpace.compZero_val], by simp⟩
        | @insert a v hav ih =>
          obtain ⟨r, hr_val, hr_cl⟩ := ih
          have hdisj_ar : A.inf (qk a).val r.val = 0 := by
            by_contra hne
            obtain ⟨ψ, hψ⟩ := A.clopen_nonempty (p := A.compInf (qk a) r) hne
            rw [A.clopen_inf, hr_cl, mem_inter_iff, mem_iUnion₂] at hψ
            obtain ⟨hψa, b, hbv, hψb⟩ := hψ
            have hab : a ≠ b := fun h ↦ hav (h ▸ hbv)
            have h0 : A.clopen (A.compInf (qk a) (qk b)) = ∅ := by
              rw [show A.compInf (qk a) (qk b) = A.compZero from Subtype.ext (hqk_disj a b hab),
                A.clopen_zero]
            have hmem : ψ ∈ A.clopen (A.compInf (qk a) (qk b)) := by
              rw [A.clopen_inf]; exact ⟨hψa, hψb⟩
            rw [h0] at hmem
            exact hmem
          refine ⟨A.compSup (qk a) r, ?_, ?_⟩
          · change A.sup (qk a).val r.val = ∑ k ∈ insert a v, (qk k).val
            rw [Finset.sum_insert hav, ← hr_val]
            have h := A.sup_add_inf (qk a).val r.val
            rwa [hdisj_ar, add_zero] at h
          · rw [A.clopen_sup, hr_cl]
            ext ψ; simp [Finset.mem_insert]
      obtain ⟨r, hr_val, hr_cl⟩ := hfold Finset.univ
      rw [← hr_val]
      by_contra hne
      have hdiff_ne : (A.compCompl r).val ≠ 0 := by
        intro h0
        exact hne (sub_eq_zero.mp h0).symm
      obtain ⟨ψ, hψ⟩ := A.clopen_nonempty hdiff_ne
      rw [A.clopen_compl, hr_cl] at hψ
      obtain ⟨k, hψk⟩ := hqk_cover ψ
      exact hψ (mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, hψk⟩)
    let u : StrongDual ℝ E := ∑ k : Fin N, g (φk k) • (qk k).val
    refine ⟨kakutaniLi A u, ?_, ⟨u, rfl⟩⟩
    rw [mem_ball, dist_eq_norm, ContinuousMap.norm_lt_iff _ hε]
    intro ψ
    obtain ⟨k, hψk⟩ := hqk_cover ψ
    have hval : kakutaniLi A u ψ = g (φk k) := by
      change stoneVal A ψ (∑ j : Fin N, g (φk j) • (qk j).val) = g (φk k)
      have hψk' : ψ.val (qk k) = true := hψk
      have huniq := exists_unique_of_disjoint_sum A qk hqk_disj hqk_sum ψ
      rw [stoneVal_disjoint_sum A _ qk hqk_disj hqk_sum ψ, Finset.sum_eq_single k]
      · exact ite_eq_left hψk'
      · intro j _ hjk
        have hjf : ψ.val (qk j) ≠ true := fun h ↦ hjk (huniq.unique h hψk')
        exact ite_eq_right fun h ↦ (hjf h).elim
      · intro h; exact (h (Finset.mem_univ k)).elim
    change |kakutaniLi A u ψ - g ψ| < ε
    rw [hval, abs_sub_comm]
    have hψp : ψ ∈ A.clopen (pk k) := by
      rw [hqk_clopen] at hψk; exact hψk.1
    exact hpdist (φk k) ψ hψp
  intro g
  have hmem : g ∈ Set.range (kakutaniLi A) := by
    rw [← hclosed.closure_eq, hdense.closure_eq]
    exact mem_univ g
  exact hmem

/-- **Kakutani AM-space representation equivalence**: `StrongDual ℝ E` is linearly isometric to
`C(A.StoneSpace, ℝ)`. -/
noncomputable def DualAMSpace.kakutaniEquiv : StrongDual ℝ E ≃ₗᵢ[ℝ] C(A.StoneSpace, ℝ) :=
  LinearIsometryEquiv.ofSurjective (kakutaniLi A) (kakutaniLi_surjective A)

lemma DualAMSpace.kakutaniEquiv_apply_comp (p : A.Comp) (φ : A.StoneSpace) :
    A.kakutaniEquiv p.val φ = if φ.val p = true then 1 else 0 := by
  change stoneVal A φ p.val = if φ.val p = true then 1 else 0
  simpa only [one_smul] using stoneVal_smul_comp A φ 1 p

lemma DualAMSpace.kakutaniEquiv_unit (φ : A.StoneSpace) :
    A.kakutaniEquiv A.unit φ = 1 := by
  have h := A.kakutaniEquiv_apply_comp A.compUnit φ
  simp only [φ.property.2.1, ↓reduceIte] at h
  exact h

lemma DualAMSpace.kakutaniEquiv_mProj (p : A.Comp) (u : StrongDual ℝ E) (φ : A.StoneSpace) :
    A.kakutaniEquiv (A.mProj p u) φ = if φ.val p = true then A.kakutaniEquiv u φ else 0 :=
  stoneVal_mProj A φ p u

lemma DualAMSpace.kakutaniEquiv_nonneg_iff (u : StrongDual ℝ E) :
    A.le 0 u ↔ ∀ φ : A.StoneSpace, 0 ≤ A.kakutaniEquiv u φ := by
  constructor
  · intro hu φ
    change 0 ≤ stoneVal A φ u
    refine le_csSup (stoneVal_bddAbove A φ u) ⟨A.compUnit, φ.property.2.1, ?_⟩
    rwa [zero_smul, A.mProj_unit_comp]
  · intro hnonneg
    have hneg_zero : A.negPart u = 0 := by
      refine norm_eq_zero.mp (_root_.le_antisymm ?_ (norm_nonneg _))
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨n, c, d, hd, hsum, hu'⟩ := A.freudenthal u (by linarith : 0 < ε / 2)
      let u' := ∑ i, c i • (d i).val
      have hlo : A.le ((-ε / 2) • A.unit) u' := by
        have hbound : ∀ i : Fin n, A.le ((-ε / 2) • (d i).val) (c i • (d i).val) := by
          intro i
          by_cases hdi : (d i).val = 0
          · simp [hdi]
          · obtain ⟨φ, hφ⟩ := A.clopen_nonempty hdi
            have hφ' : φ.val (d i) = true := hφ
            have hval : stoneVal A φ u' = c i := by
              have huniq := exists_unique_of_disjoint_sum A d hd hsum φ
              rw [stoneVal_disjoint_sum A c d hd hsum φ, Finset.sum_eq_single i]
              · exact ite_eq_left hφ'
              · intro j _ hji
                have hjf : φ.val (d j) ≠ true := fun h ↦ hji (huniq.unique h hφ')
                exact ite_eq_right fun h ↦ (hjf h).elim
              · intro h; exact (h (Finset.mem_univ i)).elim
            have hdiff := (stoneVal_lipschitz A φ u u').trans hu'
            rw [hval, abs_sub_le_iff] at hdiff
            have hge0 : 0 ≤ stoneVal A φ u := hnonneg φ
            exact (smul_comp_le_iff A hdi).mpr (by linarith)
        have hsum_le : ∀ (s : Finset (Fin n)) (f g : Fin n → StrongDual ℝ E),
            (∀ i ∈ s, A.le (f i) (g i)) → A.le (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
          intro s f g hfg
          classical
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a t hat ih =>
            rw [Finset.sum_insert hat, Finset.sum_insert hat]
            exact A.le_add (hfg a (Finset.mem_insert_self a t))
              (ih fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
        have h1 := hsum_le Finset.univ (fun i ↦ (-ε / 2) • (d i).val) (fun i ↦ c i • (d i).val)
          (fun i _ ↦ hbound i)
        rwa [← Finset.smul_sum, hsum] at h1
      have hdiff_lo : A.le ((-ε / 2) • A.unit) (u - u') := by
        have h := ((A.norm_le_iff (u - u') (by positivity)).mp hu').1
        simpa only [neg_div] using h
      have hu_lo : A.le ((-ε) • A.unit) u := by
        have h1 := A.le_add hlo hdiff_lo
        have heq1 : (-ε / 2) • A.unit + (-ε / 2) • A.unit = (-ε) • A.unit := by module
        have heq2 : u' + (u - u') = u := by module
        rwa [heq1, heq2] at h1
      have hneg_le : A.le (A.negPart u) (ε • A.unit) := by
        refine A.sup_le ?_ (by simpa only [smul_zero] using A.le_smul hε.le A.zero_le_unit)
        have := A.le_neg hu_lo
        simpa only [neg_smul, neg_neg] using this
      exact (A.norm_le_iff_of_nonneg (A.negPart_nonneg u) hε.le).mpr hneg_le
    have hpos := A.posPart_sub_negPart u
    rw [hneg_zero, sub_zero] at hpos
    rw [← hpos]
    exact A.posPart_nonneg u

lemma DualAMSpace.kakutaniEquiv_le_iff (u v : StrongDual ℝ E) :
    A.le u v ↔ ∀ φ : A.StoneSpace, A.kakutaniEquiv u φ ≤ A.kakutaniEquiv v φ := by
  rw [A.le_iff_sub_nonneg, A.kakutaniEquiv_nonneg_iff]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, sub_nonneg]

end KakutaniRepresentation

end PaperLib.Analysis.Normed.L1Predual

