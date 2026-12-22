module

public import PaperLib.Combinatorics.HeffterArray.Basic
public import PaperLib.Combinatorics.RibbonGraph.RotationMap.Faces
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Archdeacon Embeddings of Complete Graphs from Heffter Arrays

This module formalizes Archdeacon's construction of orientable embeddings (rotation systems) of
the complete graph `K_G` on a finite additive abelian group `G` from a quasi-Heffter array
`QH(m, n; h, k)` equipped with row and column permutations `ωr, ωc : Equiv.Perm (entrySet A)`:

1. **Local rotation (`archdeaconLocalRot`)**: on `G \ {0}`, sends `a ∈ entrySet A` to `-ωr a` and
   `-a ∉ entrySet A` (with `a ∈ entrySet A`) to `ωc a`, forming a single cycle whenever
   `IsCompatibleOrdering ωr ωc` holds (`isSingleCycle_archdeaconLocalRot`).
2. **Global rotation (`archdeaconRot`)**: translates the local rotation across all vertices of
   `(⊤ : SimpleGraph G)`, yielding a valid graph rotation system (`isGraphRotation_archdeaconRot`)
   invariant under right translation `translationGraphIso g`
   (`translationGraphIso_comm_archdeaconRot`).
3. **Facial walks, face degrees, and biembeddings**: computes the `SimpleGraph.rotationFacePerm`
   and `archFacePerm` orbits, proves that every face incident to a dart `d` has degree `h` when
   `d.snd - d.fst ∈ entrySet A` and `k` otherwise (`rotationFaceDegree_archdeaconRot_of_mem`,
   `rotationFaceDegree_archdeaconRot_of_notMem`), and deduces that every undirected edge carries
   one `h`-face and one `k`-face (`exists_faceDegree_eq_h_and_k`).
4. **Simple-cycle boundary walks**: defines `faceBoundaryWalk` along `SimpleGraph.faceCycleEquiv`,
   proves `isCycle_faceBoundaryWalk_of_injOn`, and deduces that every face boundary walk of
   `archdeaconRot` is a simple cycle when `IsCompatibleOrdering ωr ωc` and all row and column
   orderings are simple (`isCycle_faceBoundaryWalk_archdeaconRot`).

## Main declarations

- `HeffterArray.archdeaconLocalRot`, `HeffterArray.coe_archdeaconLocalRot_of_mem`,
  `HeffterArray.coe_archdeaconLocalRot_of_notMem`,
  `HeffterArray.coe_archdeaconLocalRot_symm_of_mem`,
  `HeffterArray.coe_archdeaconLocalRot_symm_of_notMem`,
  `HeffterArray.isSingleCycle_archdeaconLocalRot`.
- `HeffterArray.archdeaconRot`, `HeffterArray.archdeaconRot_fst`, `HeffterArray.archdeaconRot_snd`,
  `HeffterArray.archdeaconRot_symm_fst`, `HeffterArray.archdeaconRot_symm_snd`,
  `HeffterArray.isGraphRotation_archdeaconRot`.
- `HeffterArray.rotationFacePerm_archdeaconRot_fst`,
  `HeffterArray.rotationFacePerm_archdeaconRot_snd_of_mem`,
  `HeffterArray.rotationFacePerm_archdeaconRot_snd_of_notMem`,
  `HeffterArray.rotationFacePerm_archdeaconRot_pow_sub_of_mem`,
  `HeffterArray.rotationFacePerm_archdeaconRot_pow_fst_of_mem`,
  `HeffterArray.rotationFacePerm_archdeaconRot_pow_sub_of_notMem`,
  `HeffterArray.rotationFacePerm_archdeaconRot_pow_fst_of_notMem`,
  `HeffterArray.rotationFaceDegree_archdeaconRot_of_mem`,
  `HeffterArray.rotationFaceDegree_archdeaconRot_of_notMem`,
  `HeffterArray.exists_faceDegree_eq_h_and_k`.
- `HeffterArray.archFacePerm`, `HeffterArray.archFacePerm_def`, `HeffterArray.archFacePerm_apply`,
  `HeffterArray.archFacePerm_conj_rotationFacePerm`, `HeffterArray.archFacePerm_pow_fst_of_mem`,
  `HeffterArray.archFacePerm_pow_fst_of_notMem`.
- `HeffterArray.translationGraphIso`, `HeffterArray.translationGraphIso_apply`,
  `HeffterArray.translationGraphIso_symm_apply`,
  `HeffterArray.translationGraphIso_comm_archdeaconRot`,
  `HeffterArray.translationGraphIso_sharplyTransitive`,
  `HeffterArray.translationGraphIso_zero_apply`.
- `HeffterArray.faceBoundaryWalk`, `HeffterArray.length_faceBoundaryWalk`,
  `HeffterArray.isCycle_faceBoundaryWalk_of_injOn`,
  `HeffterArray.length_faceBoundaryWalk_archdeaconRot_of_mem`,
  `HeffterArray.length_faceBoundaryWalk_archdeaconRot_of_notMem`,
  `HeffterArray.isCycle_faceBoundaryWalk_archdeaconRot`.

## Source correspondence

- Archdeacon's embedding theorem for Heffter arrays (Archdeacon 2015).

## References

* Simone Costa, Lorenzo Mella, *A class of highly symmetric Archdeacon embeddings*,
  arXiv:2212.08491 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace HeffterArray

/-! ### 1. Archdeacon local rotation on `G \ {0}` -/

section LocalRotation

variable {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : PartiallyFilledArray m n G}

private lemma neZero_of_mem (hA : IsQuasiHeffterArray A h k) {a : G} (ha : a ∈ entrySet A) :
    a ≠ 0 :=
  fun h0 ↦ hA.zero_notMem_entrySet (h0 ▸ ha)

private lemma neg_neZero_of_mem (hA : IsQuasiHeffterArray A h k) {a : G} (ha : a ∈ entrySet A) :
    -a ≠ 0 :=
  neg_ne_zero.mpr (neZero_of_mem hA ha)

private lemma neg_mem_of_notMem (hA : IsQuasiHeffterArray A h k) {a : G} (ha_ne : a ≠ 0)
    (ha : a ∉ entrySet A) : -a ∈ entrySet A :=
  (hA.mem_or_neg_mem ha_ne).resolve_left ha

/-- Piecewise local rotation map on `{x : G // x ≠ 0}` induced by `π₁` on `entrySet A` and
`π₂` on `-entrySet A`. -/
def localRotFun (hA : IsQuasiHeffterArray A h k)
    (π₁ π₂ : Equiv.Perm (entrySet A)) (x : {y : G // y ≠ 0}) : {y : G // y ≠ 0} :=
  if hx : x.val ∈ entrySet A then
    ⟨-(π₁ ⟨x.val, hx⟩).val,
      neg_ne_zero.mpr fun h0 ↦ hA.zero_notMem_entrySet (h0 ▸ (π₁ ⟨x.val, hx⟩).property)⟩
  else
    ⟨(π₂ ⟨-x.val, (hA.mem_or_neg_mem x.property).resolve_left hx⟩).val,
      fun h0 ↦ hA.zero_notMem_entrySet
        (h0 ▸ (π₂ ⟨-x.val, (hA.mem_or_neg_mem x.property).resolve_left hx⟩).property)⟩

private lemma localRotFun_of_mem (hA : IsQuasiHeffterArray A h k)
    (π₁ π₂ : Equiv.Perm (entrySet A)) {a : G} {ha_ne : a ≠ 0} (ha : a ∈ entrySet A) :
    (localRotFun hA π₁ π₂ ⟨a, ha_ne⟩).val = -(π₁ ⟨a, ha⟩).val := by
  dsimp only [localRotFun]
  exact congrArg Subtype.val (dite_eq_left ha)

private lemma localRotFun_of_notMem (hA : IsQuasiHeffterArray A h k)
    (π₁ π₂ : Equiv.Perm (entrySet A)) {a : G} {ha_ne : a ≠ 0} (ha : a ∉ entrySet A) :
    (localRotFun hA π₁ π₂ ⟨a, ha_ne⟩).val =
      (π₂ ⟨-a, neg_mem_of_notMem hA ha_ne ha⟩).val := by
  dsimp only [localRotFun]
  exact congrArg Subtype.val (dite_eq_right ha)

/-- Left-inverse property of `localRotFun`. -/
lemma localRotFun_inv (hA : IsQuasiHeffterArray A h k)
    (π₁ π₂ : Equiv.Perm (entrySet A)) (x : {y : G // y ≠ 0}) :
    localRotFun hA π₂.symm π₁.symm (localRotFun hA π₁ π₂ x) = x := by
  rcases x with ⟨a, ha_ne⟩
  by_cases ha : a ∈ entrySet A
  · have hb_mem : (π₁ ⟨a, ha⟩).val ∈ entrySet A := (π₁ ⟨a, ha⟩).property
    have hb_ne : -(π₁ ⟨a, ha⟩).val ≠ 0 := neg_neZero_of_mem hA hb_mem
    have hb_not : -(π₁ ⟨a, ha⟩).val ∉ entrySet A := hA.neg_notMem_entrySet hb_mem
    have hy : localRotFun hA π₁ π₂ ⟨a, ha_ne⟩ = ⟨-(π₁ ⟨a, ha⟩).val, hb_ne⟩ :=
      Subtype.ext (localRotFun_of_mem hA π₁ π₂ ha)
    rw [hy]
    ext
    rw [localRotFun_of_notMem hA π₂.symm π₁.symm hb_not]
    have harg : (⟨-(-(π₁ ⟨a, ha⟩).val), neg_mem_of_notMem hA hb_ne hb_not⟩ : entrySet A) =
        π₁ ⟨a, ha⟩ := Subtype.ext (neg_neg _)
    rw [harg, Equiv.symm_apply_apply]
  · have hna : -a ∈ entrySet A := neg_mem_of_notMem hA ha_ne ha
    have hb_mem : (π₂ ⟨-a, hna⟩).val ∈ entrySet A := (π₂ ⟨-a, hna⟩).property
    have hb_ne : (π₂ ⟨-a, hna⟩).val ≠ 0 := neZero_of_mem hA hb_mem
    have hy : localRotFun hA π₁ π₂ ⟨a, ha_ne⟩ = ⟨(π₂ ⟨-a, hna⟩).val, hb_ne⟩ :=
      Subtype.ext (localRotFun_of_notMem hA π₁ π₂ ha)
    rw [hy]
    ext
    rw [localRotFun_of_mem hA π₂.symm π₁.symm hb_mem]
    have harg : (⟨(π₂ ⟨-a, hna⟩).val, hb_mem⟩ : entrySet A) = π₂ ⟨-a, hna⟩ := rfl
    rw [harg, Equiv.symm_apply_apply, neg_neg]

/-- Archdeacon's local cyclic permutation on `{x : G // x ≠ 0}` associated to a quasi-Heffter
array `A` and permutations `ωr, ωc : Equiv.Perm (entrySet A)`. -/
def archdeaconLocalRot (hA : IsQuasiHeffterArray A h k) (ωr ωc : Equiv.Perm (entrySet A)) :
    Equiv.Perm {x : G // x ≠ 0} where
  toFun := localRotFun hA ωr ωc
  invFun := localRotFun hA ωc.symm ωr.symm
  left_inv x := localRotFun_inv hA ωr ωc x
  right_inv x := by simpa only [Equiv.symm_symm] using localRotFun_inv hA ωc.symm ωr.symm x

/-- Value of `archdeaconLocalRot hA ωr ωc ⟨a, ha_ne⟩` when `a ∈ entrySet A`. -/
@[simp] lemma coe_archdeaconLocalRot_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {a : G} {ha_ne : a ≠ 0} (ha : a ∈ entrySet A) :
    (archdeaconLocalRot hA ωr ωc ⟨a, ha_ne⟩).val = -(ωr ⟨a, ha⟩).val :=
  localRotFun_of_mem hA ωr ωc ha

/-- Value of `archdeaconLocalRot hA ωr ωc ⟨a, ha_ne⟩` when `a ∉ entrySet A`. -/
@[simp] lemma coe_archdeaconLocalRot_of_notMem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {a : G} {ha_ne : a ≠ 0} (ha : a ∉ entrySet A) :
    (archdeaconLocalRot hA ωr ωc ⟨a, ha_ne⟩).val =
      (ωc ⟨-a, (hA.mem_or_neg_mem ha_ne).resolve_left ha⟩).val :=
  localRotFun_of_notMem hA ωr ωc ha

/-- Value of `(archdeaconLocalRot hA ωr ωc).symm ⟨a, ha_ne⟩` when `a ∈ entrySet A`. -/
@[simp] lemma coe_archdeaconLocalRot_symm_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {a : G} {ha_ne : a ≠ 0} (ha : a ∈ entrySet A) :
    ((archdeaconLocalRot hA ωr ωc).symm ⟨a, ha_ne⟩).val = -(ωc.symm ⟨a, ha⟩).val :=
  localRotFun_of_mem hA ωc.symm ωr.symm ha

/-- Value of `(archdeaconLocalRot hA ωr ωc).symm ⟨a, ha_ne⟩` when `a ∉ entrySet A`. -/
@[simp] lemma coe_archdeaconLocalRot_symm_of_notMem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {a : G} {ha_ne : a ≠ 0} (ha : a ∉ entrySet A) :
    ((archdeaconLocalRot hA ωr ωc).symm ⟨a, ha_ne⟩).val =
      (ωr.symm ⟨-a, (hA.mem_or_neg_mem ha_ne).resolve_left ha⟩).val :=
  localRotFun_of_notMem hA ωc.symm ωr.symm ha

/-- When `ωr` and `ωc` are compatible (`IsCompatibleOrdering ωr ωc`), `archdeaconLocalRot hA ωr ωc`
is a single cycle on `{x : G // x ≠ 0}`. -/
theorem isSingleCycle_archdeaconLocalRot (hA : IsQuasiHeffterArray A h k)
    {ωr ωc : Equiv.Perm (entrySet A)} (hcompat : IsCompatibleOrdering ωr ωc) :
    IsSingleCycle (archdeaconLocalRot hA ωr ωc) := by
  let σ := archdeaconLocalRot hA ωr ωc
  let inl : entrySet A → {x : G // x ≠ 0} := fun u ↦ ⟨u.val, neZero_of_mem hA u.property⟩
  let inr : entrySet A → {x : G // x ≠ 0} := fun u ↦ ⟨-u.val, neg_neZero_of_mem hA u.property⟩
  have hσ_inl : ∀ u : entrySet A, σ (inl u) = inr (ωr u) := fun u ↦
    Subtype.ext (coe_archdeaconLocalRot_of_mem hA ωr ωc u.property)
  have hσ_inr : ∀ u : entrySet A, σ (inr u) = inl (ωc u) := fun u ↦ by
    ext
    rw [coe_archdeaconLocalRot_of_notMem hA ωr ωc (hA.neg_notMem_entrySet u.property)]
    congr 2
    exact Subtype.ext (neg_neg u.val)
  have hpow : ∀ (t : ℕ) (u : entrySet A), (σ ^ (2 * t)) (inl u) = inl (((ωc * ωr) ^ t) u) := by
    intro t
    induction t with
    | zero => intro u; rfl
    | succ t ih =>
      intro u
      rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_two, Equiv.Perm.mul_apply,
        hσ_inl, hσ_inr, ih, pow_succ, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  have hreach : ∀ x : {x : G // x ≠ 0}, ∃ u : entrySet A, σ.SameCycle x (inl u) := by
    intro x
    by_cases hx : x.val ∈ entrySet A
    · exact ⟨⟨x.val, hx⟩, Equiv.Perm.SameCycle.refl σ x⟩
    · refine ⟨ωc ⟨-x.val, neg_mem_of_notMem hA x.property hx⟩, ⟨1, ?_⟩⟩
      rw [zpow_one]
      exact Subtype.ext (coe_archdeaconLocalRot_of_notMem hA ωr ωc hx)
  rw [isSingleCycle_iff]
  intro x y
  obtain ⟨u, hxu⟩ := hreach x
  obtain ⟨v, hyv⟩ := hreach y
  obtain ⟨t, ht⟩ := ((isCompatibleOrdering_iff.mp hcompat) u v).exists_nat_pow_eq
  have huv : σ.SameCycle (inl u) (inl v) :=
    ⟨((2 * t : ℕ) : ℤ), by rw [zpow_natCast, hpow t u, ht]⟩
  exact hxu.trans (huv.trans hyv.symm)

end LocalRotation

/-! ### 2. Archdeacon global rotation on `(⊤ : SimpleGraph G)` -/

section GlobalRotation

variable {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : PartiallyFilledArray m n G}

/-- Archdeacon's global dart rotation on `(⊤ : SimpleGraph G)` induced by `archdeaconLocalRot`. -/
def archdeaconRot (hA : IsQuasiHeffterArray A h k) (ωr ωc : Equiv.Perm (entrySet A)) :
    Equiv.Perm (⊤ : SimpleGraph G).Dart where
  toFun d :=
    let v := archdeaconLocalRot hA ωr ωc ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩
    ⟨(d.fst, d.fst + v.val), (SimpleGraph.top_adj _ _).mpr
      fun heq ↦ v.property (add_left_cancel (heq.symm.trans (add_zero d.fst).symm))⟩
  invFun d :=
    let v := (archdeaconLocalRot hA ωr ωc).symm ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩
    ⟨(d.fst, d.fst + v.val), (SimpleGraph.top_adj _ _).mpr
      fun heq ↦ v.property (add_left_cancel (heq.symm.trans (add_zero d.fst).symm))⟩
  left_inv d := by
    ext
    · rfl
    · dsimp only
      have hsub : (⟨(d.fst + (archdeaconLocalRot hA ωr ωc
          ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).val) - d.fst,
          sub_ne_zero.mpr ((SimpleGraph.top_adj _ _).mpr
            fun heq ↦ (archdeaconLocalRot hA ωr ωc
              ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).property
              (add_left_cancel (heq.symm.trans (add_zero d.fst).symm))).symm⟩ :
          {x : G // x ≠ 0}) =
          archdeaconLocalRot hA ωr ωc ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩ :=
        Subtype.ext (add_sub_cancel_left _ _)
      rw [hsub, Equiv.symm_apply_apply, add_sub_cancel]
  right_inv d := by
    ext
    · rfl
    · dsimp only
      have hsub : (⟨(d.fst + ((archdeaconLocalRot hA ωr ωc).symm
          ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).val) - d.fst,
          sub_ne_zero.mpr ((SimpleGraph.top_adj _ _).mpr
            fun heq ↦ ((archdeaconLocalRot hA ωr ωc).symm
              ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).property
              (add_left_cancel (heq.symm.trans (add_zero d.fst).symm))).symm⟩ :
          {x : G // x ≠ 0}) =
          (archdeaconLocalRot hA ωr ωc).symm ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩ :=
        Subtype.ext (add_sub_cancel_left _ _)
      rw [hsub, Equiv.apply_symm_apply, add_sub_cancel]

/-- Applying `archdeaconRot` preserves the source vertex `d.fst` of a dart. -/
@[simp] lemma archdeaconRot_fst (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (d : (⊤ : SimpleGraph G).Dart) :
    (archdeaconRot hA ωr ωc d).fst = d.fst := rfl

/-- Head vertex `(archdeaconRot hA ωr ωc d).snd` of the rotated dart. -/
@[simp] lemma archdeaconRot_snd (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (d : (⊤ : SimpleGraph G).Dart) :
    (archdeaconRot hA ωr ωc d).snd =
      d.fst + (archdeaconLocalRot hA ωr ωc ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).val := rfl

/-- Applying `(archdeaconRot hA ωr ωc).symm` preserves the source vertex `d.fst` of a dart. -/
@[simp] lemma archdeaconRot_symm_fst (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (d : (⊤ : SimpleGraph G).Dart) :
    ((archdeaconRot hA ωr ωc).symm d).fst = d.fst := rfl

/-- Head vertex `((archdeaconRot hA ωr ωc).symm d).snd` of the inversely rotated dart. -/
@[simp] lemma archdeaconRot_symm_snd (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (d : (⊤ : SimpleGraph G).Dart) :
    ((archdeaconRot hA ωr ωc).symm d).snd =
      d.fst +
        ((archdeaconLocalRot hA ωr ωc).symm ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).val :=
  rfl

private lemma archdeaconRot_pow_apply (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (t : ℕ) (d : (⊤ : SimpleGraph G).Dart) :
    ((archdeaconRot hA ωr ωc ^ t) d).fst = d.fst ∧
      ((archdeaconRot hA ωr ωc ^ t) d).snd =
        d.fst +
          ((archdeaconLocalRot hA ωr ωc ^ t) ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).val := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    rcases hdt : (archdeaconRot hA ωr ωc ^ t) d with ⟨⟨u, v⟩, hadj⟩
    have hu : u = d.fst := by simpa [hdt] using ih.1
    have hv : v = d.fst +
        ((archdeaconLocalRot hA ωr ωc ^ t) ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩).val := by
      simpa [hdt] using ih.2
    refine ⟨hu, ?_⟩
    rw [archdeaconRot_snd]
    have hfst : (⟨(u, v), hadj⟩ : (⊤ : SimpleGraph G).Dart).fst = d.fst := hu
    have hsub : (⟨(⟨(u, v), hadj⟩ : (⊤ : SimpleGraph G).Dart).snd -
        (⟨(u, v), hadj⟩ : (⊤ : SimpleGraph G).Dart).fst,
        sub_ne_zero.mpr (⟨(u, v), hadj⟩ : (⊤ : SimpleGraph G).Dart).adj.symm⟩ :
        {x : G // x ≠ 0}) =
        (archdeaconLocalRot hA ωr ωc ^ t) ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩ :=
      Subtype.ext (by change v - u = _; rw [hv, hu, add_sub_cancel_left])
    rw [hsub, hfst, ← Equiv.Perm.mul_apply, ← pow_succ']

/-- When `ωr` and `ωc` are compatible, `archdeaconRot hA ωr ωc` is a graph rotation system on
`(⊤ : SimpleGraph G)`. -/
theorem isGraphRotation_archdeaconRot (hA : IsQuasiHeffterArray A h k)
    {ωr ωc : Equiv.Perm (entrySet A)} (hcompat : IsCompatibleOrdering ωr ωc) :
    (⊤ : SimpleGraph G).IsGraphRotation (archdeaconRot hA ωr ωc) := by
  rw [SimpleGraph.isGraphRotation_iff]
  intro d₁ d₂
  constructor
  · intro hcyc
    obtain ⟨t, ht⟩ := hcyc.exists_nat_pow_eq
    rw [← ht]
    exact (archdeaconRot_pow_apply hA ωr ωc t d₁).1.symm
  · intro hfst
    have hloc := isSingleCycle_archdeaconLocalRot hA hcompat
      ⟨d₁.snd - d₁.fst, sub_ne_zero.mpr d₁.adj.symm⟩
      ⟨d₂.snd - d₂.fst, sub_ne_zero.mpr d₂.adj.symm⟩
    obtain ⟨t, ht⟩ := hloc.exists_nat_pow_eq
    refine ⟨(t : ℤ), ?_⟩
    rw [zpow_natCast]
    have hpow := archdeaconRot_pow_apply hA ωr ωc t d₁
    ext
    · exact hpow.1.trans hfst
    · rw [hpow.2, ht, hfst, add_sub_cancel]

end GlobalRotation

/-! ### 3. Facial walks, face degrees, `archFacePerm`, and translations -/

section DartPermHelpers

variable {G : Type*} [AddCommGroup G]

private lemma dartPerm_pow_fst_and_sub {α : Type*} (ψ : Equiv.Perm (⊤ : SimpleGraph G).Dart)
    (π : Equiv.Perm α) (f : α → G)
    (hstep : ∀ (e : (⊤ : SimpleGraph G).Dart) (y : α),
      e.snd - e.fst = f y → (ψ e).fst = e.snd ∧ (ψ e).snd - (ψ e).fst = f (π y))
    {d : (⊤ : SimpleGraph G).Dart} {x : α} (hx : d.snd - d.fst = f x) (t : ℕ) :
    ((ψ ^ t) d).snd - ((ψ ^ t) d).fst = f ((π ^ t) x) ∧
      ((ψ ^ t) d).fst = d.fst + ∑ s ∈ Finset.range t, f ((π ^ s) x) := by
  induction t with
  | zero => simp [hx]
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
    obtain ⟨hfst, hsub⟩ := hstep ((ψ ^ t) d) ((π ^ t) x) ih.1
    refine ⟨hsub, ?_⟩
    rw [hfst, ← add_sub_cancel ((ψ ^ t) d).fst ((ψ ^ t) d).snd, ih.1, ih.2, add_assoc,
      Finset.sum_range_succ]

private lemma perm_pow_symm_pow {α : Type*} (π : Equiv.Perm α) (t : ℕ) (y : α) :
    (π ^ t) ((π.symm ^ t) y) = y := by
  induction t generalizing y with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, pow_succ, Equiv.Perm.mul_apply,
      ih (π.symm y), Equiv.apply_symm_apply]

private lemma perm_symm_pow_pow {α : Type*} (π : Equiv.Perm α) (t : ℕ) (y : α) :
    (π.symm ^ t) ((π ^ t) y) = y :=
  perm_pow_symm_pow π.symm t y

private lemma minimalPeriod_symm_eq {α : Type*} (π : Equiv.Perm α) (x : α) :
    Function.minimalPeriod π.symm x = Function.minimalPeriod π x := by
  have hper : ∀ t : ℕ, Function.IsPeriodicPt π.symm t x ↔ Function.IsPeriodicPt π t x := by
    intro t
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    constructor
    · intro h
      have h' := congrArg (π ^ t) h
      rwa [perm_pow_symm_pow, eq_comm] at h'
    · intro h
      have h' := congrArg (π.symm ^ t) h
      rwa [perm_symm_pow_pow, eq_comm] at h'
  exact Nat.dvd_antisymm
    ((hper _).mpr (Function.isPeriodicPt_minimalPeriod π x)).minimalPeriod_dvd
    ((hper _).mp (Function.isPeriodicPt_minimalPeriod π.symm x)).minimalPeriod_dvd

private lemma sum_range_symm_orbit_eq_zero {α : Type*} (π : Equiv.Perm α) (f : α → G)
    (x : α) (p : ℕ) (hper : (π ^ p) x = x)
    (hsum : ∀ y : α, ∑ t : Fin p, f ((π ^ t.val) y) = 0) :
    ∑ s ∈ Finset.range p, f ((π.symm ^ s) x) = 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  have hterm : ∀ s : Fin p, (π.symm ^ s.val) x = (π ^ (Fin.rev s).val) (π x) := by
    intro s
    have hlt : s.val < p := s.isLt
    have hrev : s.val + (Fin.rev s).val = p - 1 := by simp [Fin.val_rev]; omega
    have hpow : (π ^ s.val) ((π ^ (Fin.rev s).val) (π x)) = x := by
      rw [← Equiv.Perm.mul_apply, ← pow_add, hrev]
      change ((π ^ (p - 1)) * π) x = x
      rw [← pow_succ π (p - 1), Nat.sub_add_cancel (Nat.zero_lt_of_lt hlt), hper]
    have hinv := congrArg (π.symm ^ s.val) hpow
    rw [perm_symm_pow_pow] at hinv
    exact hinv.symm
  simp_rw [hterm]
  change ∑ s : Fin p, f ((π ^ (Fin.revPerm s).val) (π x)) = 0
  rw [Equiv.sum_comp Fin.revPerm (fun t : Fin p ↦ f ((π ^ t.val) (π x)))]
  exact hsum (π x)

private lemma minimalPeriod_dartPerm_eq {α : Type*} (ψ : Equiv.Perm (⊤ : SimpleGraph G).Dart)
    (π : Equiv.Perm α) (f : α → G) (hf : Function.Injective f)
    (hstep : ∀ (e : (⊤ : SimpleGraph G).Dart) (y : α),
      e.snd - e.fst = f y → (ψ e).fst = e.snd ∧ (ψ e).snd - (ψ e).fst = f (π y))
    {d : (⊤ : SimpleGraph G).Dart} {x : α} (hx : d.snd - d.fst = f x)
    {p : ℕ} (hp : Function.minimalPeriod π x = p)
    (hsum : ∑ s ∈ Finset.range p, f ((π ^ s) x) = 0) :
    Function.minimalPeriod ψ d = p := by
  have hpow := dartPerm_pow_fst_and_sub ψ π f hstep hx
  have hper_π : (π ^ p) x = x := by
    rw [← hp, Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have hper_ψ : Function.IsPeriodicPt ψ p d := by
    rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow]
    ext
    · rw [(hpow p).2, hsum, add_zero]
    · have h1 := (hpow p).1
      rw [(hpow p).2, hsum, add_zero, hper_π, ← hx, sub_eq_iff_eq_add] at h1
      rw [h1, sub_add_cancel]
  refine Nat.dvd_antisymm hper_ψ.minimalPeriod_dvd ?_
  set q := Function.minimalPeriod ψ d
  have hq : (ψ ^ q) d = d := Function.iterate_minimalPeriod
  have hfx : f ((π ^ q) x) = f x := by
    rw [← (hpow q).1, hq, hx]
  have hper_q : Function.IsPeriodicPt π q x := hf hfx
  rw [← hp]
  exact hper_q.minimalPeriod_dvd

end DartPermHelpers

section FacialWalksAndDegrees

variable {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : PartiallyFilledArray m n G}

/-- Source vertex of `SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) d`
is `d.snd`. -/
lemma rotationFacePerm_archdeaconRot_fst (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (d : (⊤ : SimpleGraph G).Dart) :
    (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) d).fst = d.snd := by
  rw [SimpleGraph.rotationFacePerm_apply]
  exact (archdeaconRot_symm_fst hA ωr ωc d.symm).trans rfl

/-- Head vertex of `SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) d`
when `d.snd - d.fst ∈ entrySet A`. -/
lemma rotationFacePerm_archdeaconRot_snd_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {d : (⊤ : SimpleGraph G).Dart}
    (ha : d.snd - d.fst ∈ entrySet A) :
    (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) d).snd =
      d.snd + (ωr.symm ⟨d.snd - d.fst, ha⟩).val := by
  rw [SimpleGraph.rotationFacePerm_apply]
  change ((archdeaconRot hA ωr ωc).symm d.symm).snd = _
  rw [archdeaconRot_symm_snd]
  have hnot : d.fst - d.snd ∉ entrySet A := by
    rw [← neg_sub d.snd d.fst]
    exact hA.neg_notMem_entrySet ha
  change d.snd + ((archdeaconLocalRot hA ωr ωc).symm
    ⟨d.fst - d.snd, sub_ne_zero.mpr d.adj⟩).val = _
  rw [coe_archdeaconLocalRot_symm_of_notMem hA ωr ωc hnot]
  congr 3
  exact Subtype.ext (neg_sub d.fst d.snd)

/-- Head vertex of `SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) d`
when `d.snd - d.fst ∉ entrySet A`. -/
lemma rotationFacePerm_archdeaconRot_snd_of_notMem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {d : (⊤ : SimpleGraph G).Dart}
    (ha : d.snd - d.fst ∉ entrySet A) :
    (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) d).snd =
      d.snd - (ωc.symm ⟨-(d.snd - d.fst),
        (hA.mem_or_neg_mem (sub_ne_zero.mpr d.adj.symm)).resolve_left ha⟩).val := by
  rw [SimpleGraph.rotationFacePerm_apply]
  change ((archdeaconRot hA ωr ωc).symm d.symm).snd = _
  rw [archdeaconRot_symm_snd]
  have hmem : d.fst - d.snd ∈ entrySet A := by
    rw [← neg_sub d.snd d.fst]
    exact neg_mem_of_notMem hA (sub_ne_zero.mpr d.adj.symm) ha
  change d.snd + ((archdeaconLocalRot hA ωr ωc).symm
    ⟨d.fst - d.snd, sub_ne_zero.mpr d.adj⟩).val = _
  rw [coe_archdeaconLocalRot_symm_of_mem hA ωr ωc hmem, ← sub_eq_add_neg]
  congr 3
  exact Subtype.ext (neg_sub d.snd d.fst).symm

private lemma rotationFacePerm_step_mem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (e : (⊤ : SimpleGraph G).Dart) (y : entrySet A)
    (hy : e.snd - e.fst = y.val) :
    (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).fst = e.snd ∧
      (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).snd -
        (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).fst =
        (ωr.symm y).val := by
  have he : e.snd - e.fst ∈ entrySet A := hy ▸ y.property
  refine ⟨rotationFacePerm_archdeaconRot_fst hA ωr ωc e, ?_⟩
  rw [rotationFacePerm_archdeaconRot_fst, rotationFacePerm_archdeaconRot_snd_of_mem hA ωr ωc he,
    add_sub_cancel_left]
  congr 1
  exact congrArg ωr.symm (Subtype.ext hy)

private lemma rotationFacePerm_step_notMem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (e : (⊤ : SimpleGraph G).Dart) (y : entrySet A)
    (hy : e.snd - e.fst = -y.val) :
    (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).fst = e.snd ∧
      (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).snd -
        (SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).fst =
        -(ωc.symm y).val := by
  have he : e.snd - e.fst ∉ entrySet A := hy ▸ hA.neg_notMem_entrySet y.property
  refine ⟨rotationFacePerm_archdeaconRot_fst hA ωr ωc e, ?_⟩
  rw [rotationFacePerm_archdeaconRot_fst,
    rotationFacePerm_archdeaconRot_snd_of_notMem hA ωr ωc he, sub_sub_cancel_left]
  congr 2
  exact congrArg ωc.symm (Subtype.ext (neg_eq_iff_eq_neg.mpr hy))

/-- Difference `snd - fst` along the `t`-th step of `SimpleGraph.rotationFacePerm` when
`d.snd - d.fst ∈ entrySet A`. -/
lemma rotationFacePerm_archdeaconRot_pow_sub_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {d : (⊤ : SimpleGraph G).Dart}
    (ha : d.snd - d.fst ∈ entrySet A) (t : ℕ) :
    ((SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G)
        (archdeaconRot hA ωr ωc) ^ t) d).snd -
      ((SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G)
        (archdeaconRot hA ωr ωc) ^ t) d).fst =
      ((ωr.symm ^ t) ⟨d.snd - d.fst, ha⟩).val :=
  (dartPerm_pow_fst_and_sub _ ωr.symm (fun y : entrySet A ↦ y.val)
    (rotationFacePerm_step_mem hA ωr ωc) rfl t).1

/-- Base vertex `.fst` along the `t`-th step of `SimpleGraph.rotationFacePerm` when
`d.snd - d.fst ∈ entrySet A`. -/
lemma rotationFacePerm_archdeaconRot_pow_fst_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {d : (⊤ : SimpleGraph G).Dart}
    (ha : d.snd - d.fst ∈ entrySet A) (t : ℕ) :
    ((SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G)
        (archdeaconRot hA ωr ωc) ^ t) d).fst =
      d.fst + ∑ s ∈ Finset.range t, ((ωr.symm ^ s) ⟨d.snd - d.fst, ha⟩).val :=
  (dartPerm_pow_fst_and_sub _ ωr.symm (fun y : entrySet A ↦ y.val)
    (rotationFacePerm_step_mem hA ωr ωc) rfl t).2

/-- Difference `snd - fst` along the `t`-th step of `SimpleGraph.rotationFacePerm` when
`d.snd - d.fst ∉ entrySet A`. -/
lemma rotationFacePerm_archdeaconRot_pow_sub_of_notMem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {d : (⊤ : SimpleGraph G).Dart}
    (ha : d.snd - d.fst ∉ entrySet A) (t : ℕ) :
    ((SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G)
        (archdeaconRot hA ωr ωc) ^ t) d).snd -
      ((SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G)
        (archdeaconRot hA ωr ωc) ^ t) d).fst =
      -((ωc.symm ^ t) ⟨-(d.snd - d.fst),
        (hA.mem_or_neg_mem (sub_ne_zero.mpr d.adj.symm)).resolve_left ha⟩).val :=
  (dartPerm_pow_fst_and_sub _ ωc.symm (fun y : entrySet A ↦ -y.val)
    (rotationFacePerm_step_notMem hA ωr ωc) (x := ⟨-(d.snd - d.fst),
      neg_mem_of_notMem hA (sub_ne_zero.mpr d.adj.symm) ha⟩) (neg_neg _).symm t).1

/-- Base vertex `.fst` along the `t`-th step of `SimpleGraph.rotationFacePerm` when
`d.snd - d.fst ∉ entrySet A`. -/
lemma rotationFacePerm_archdeaconRot_pow_fst_of_notMem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {d : (⊤ : SimpleGraph G).Dart}
    (ha : d.snd - d.fst ∉ entrySet A) (t : ℕ) :
    ((SimpleGraph.rotationFacePerm (⊤ : SimpleGraph G)
        (archdeaconRot hA ωr ωc) ^ t) d).fst =
      d.fst - ∑ s ∈ Finset.range t, ((ωc.symm ^ s) ⟨-(d.snd - d.fst),
        (hA.mem_or_neg_mem (sub_ne_zero.mpr d.adj.symm)).resolve_left ha⟩).val := by
  have h := (dartPerm_pow_fst_and_sub _ ωc.symm (fun y : entrySet A ↦ -y.val)
    (rotationFacePerm_step_notMem hA ωr ωc) (x := ⟨-(d.snd - d.fst),
      neg_mem_of_notMem hA (sub_ne_zero.mpr d.adj.symm) ha⟩) (neg_neg _).symm t).2
  simpa [Finset.sum_neg_distrib, sub_eq_add_neg] using h

/-- For a Heffter array `H(m, n; h, k)` with row and column orderings `ωR` and `ωC`, every dart
`d` with `d.snd - d.fst ∈ entrySet A` bounds a face of degree `h`. -/
theorem rotationFaceDegree_archdeaconRot_of_mem (hA : IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i))
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j))
    {d : (⊤ : SimpleGraph G).Dart} (ha : d.snd - d.fst ∈ entrySet A) :
    SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G)
      (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
      (SimpleGraph.rotationFaceOf _ _ d) = h := by
  rw [SimpleGraph.rotationFaceDegree_eq_minimalPeriod]
  let ωr := rowPerm hA.1 ωR
  let ωc := colPerm hA.1 ωC
  let x : entrySet A := ⟨d.snd - d.fst, ha⟩
  have hp : Function.minimalPeriod ωr.symm x = h :=
    (minimalPeriod_symm_eq ωr x).trans (minimalPeriod_rowPerm hA.1 ωR x)
  have hper : (ωr ^ h) x = x := by
    rw [← minimalPeriod_rowPerm hA.1 ωR x, Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have hsum : ∑ s ∈ Finset.range h, ((ωr.symm ^ s) x).val = 0 :=
    sum_range_symm_orbit_eq_zero ωr (fun y : entrySet A ↦ y.val) x h hper
      (sum_rowPerm_orbit hA ωR)
  exact minimalPeriod_dartPerm_eq _ ωr.symm (fun y : entrySet A ↦ y.val) Subtype.val_injective
    (rotationFacePerm_step_mem hA.1 ωr ωc) rfl hp hsum

/-- For a Heffter array `H(m, n; h, k)` with row and column orderings `ωR` and `ωC`, every dart
`d` with `d.snd - d.fst ∉ entrySet A` bounds a face of degree `k`. -/
theorem rotationFaceDegree_archdeaconRot_of_notMem (hA : IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i))
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j))
    {d : (⊤ : SimpleGraph G).Dart} (ha : d.snd - d.fst ∉ entrySet A) :
    SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G)
      (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
      (SimpleGraph.rotationFaceOf _ _ d) = k := by
  rw [SimpleGraph.rotationFaceDegree_eq_minimalPeriod]
  let ωr := rowPerm hA.1 ωR
  let ωc := colPerm hA.1 ωC
  let x : entrySet A := ⟨-(d.snd - d.fst), neg_mem_of_notMem hA.1 (sub_ne_zero.mpr d.adj.symm) ha⟩
  have hp : Function.minimalPeriod ωc.symm x = k :=
    (minimalPeriod_symm_eq ωc x).trans (minimalPeriod_colPerm hA.1 ωC x)
  have hper : (ωc ^ k) x = x := by
    rw [← minimalPeriod_colPerm hA.1 ωC x, Equiv.Perm.coe_pow]
    exact Function.iterate_minimalPeriod
  have hsum : ∑ s ∈ Finset.range k, -((ωc.symm ^ s) x).val = 0 := by
    rw [Finset.sum_neg_distrib, neg_eq_zero]
    exact sum_range_symm_orbit_eq_zero ωc (fun y : entrySet A ↦ y.val) x k hper
      (sum_colPerm_orbit hA ωC)
  exact minimalPeriod_dartPerm_eq _ ωc.symm (fun y : entrySet A ↦ -y.val)
    (neg_injective.comp Subtype.val_injective) (rotationFacePerm_step_notMem hA.1 ωr ωc)
    (neg_neg _).symm hp hsum

/-- **Archdeacon's Biembedding Theorem (Face Degrees)**: for every undirected edge `{x, y}` of
`(⊤ : SimpleGraph G)`, one of its two darts `⟨(x, y), hxy⟩` and `⟨(y, x), hxy.symm⟩` bounds a
face of degree `h` and the other bounds a face of degree `k`. -/
theorem exists_faceDegree_eq_h_and_k (hA : IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i))
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j))
    {x y : G} (hxy : x ≠ y) :
    (SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G)
        (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
        (SimpleGraph.rotationFaceOf _ _ ⟨(x, y), hxy⟩) = h ∧
      SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G)
        (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
        (SimpleGraph.rotationFaceOf _ _ ⟨(y, x), hxy.symm⟩) = k) ∨
    (SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G)
        (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
        (SimpleGraph.rotationFaceOf _ _ ⟨(x, y), hxy⟩) = k ∧
      SimpleGraph.rotationFaceDegree (⊤ : SimpleGraph G)
        (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
        (SimpleGraph.rotationFaceOf _ _ ⟨(y, x), hxy.symm⟩) = h) := by
  by_cases ha : y - x ∈ entrySet A
  · refine Or.inl ⟨rotationFaceDegree_archdeaconRot_of_mem hA ωR ωC ha,
      rotationFaceDegree_archdeaconRot_of_notMem hA ωR ωC ?_⟩
    change x - y ∉ entrySet A
    rw [← neg_sub y x]
    exact hA.1.neg_notMem_entrySet ha
  · refine Or.inr ⟨rotationFaceDegree_archdeaconRot_of_notMem hA ωR ωC ha,
      rotationFaceDegree_archdeaconRot_of_mem hA ωR ωC ?_⟩
    change x - y ∈ entrySet A
    rw [← neg_sub y x]
    exact neg_mem_of_notMem hA.1 (sub_ne_zero.mpr hxy.symm) ha

/-- The dual facial permutation `ρ * SimpleGraph.dartSymmPerm H` on `H.Dart`. -/
def archFacePerm {V : Type*} (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) :
    Equiv.Perm H.Dart :=
  ρ * SimpleGraph.dartSymmPerm H

/-- Definitional unfolding of `archFacePerm`. -/
lemma archFacePerm_def {V : Type*} (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart) :
    archFacePerm H ρ = ρ * SimpleGraph.dartSymmPerm H := rfl

/-- Evaluation of `archFacePerm H ρ` at `d`. -/
@[simp, grind =] lemma archFacePerm_apply {V : Type*} (H : SimpleGraph V)
    (ρ : Equiv.Perm H.Dart) (d : H.Dart) :
    archFacePerm H ρ d = ρ d.symm := rfl

/-- `archFacePerm H ρ` is conjugate via `SimpleGraph.dartSymmPerm H` to
`(SimpleGraph.rotationFacePerm H ρ)⁻¹`. -/
theorem archFacePerm_conj_rotationFacePerm {V : Type*} (H : SimpleGraph V)
    (ρ : Equiv.Perm H.Dart) :
    archFacePerm H ρ =
      (SimpleGraph.dartSymmPerm H).permCongr (SimpleGraph.rotationFacePerm H ρ)⁻¹ := by
  ext d : 1
  simp only [archFacePerm_apply, SimpleGraph.rotationFacePerm_def, mul_inv_rev, inv_inv,
    Equiv.permCongr_apply, Equiv.Perm.mul_apply, SimpleGraph.dartSymmPerm_apply]
  have hsymm : (SimpleGraph.dartSymmPerm H).symm d = d.symm := rfl
  have hinv : (SimpleGraph.dartSymmPerm H)⁻¹ (ρ d.symm) = (ρ d.symm).symm := rfl
  rw [hsymm, hinv, SimpleGraph.Dart.symm_symm]

private lemma archFacePerm_step_mem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (e : (⊤ : SimpleGraph G).Dart) (y : entrySet A)
    (hy : e.snd - e.fst = y.val) :
    (archFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).fst = e.snd ∧
      (archFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).snd -
        (archFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).fst =
        (ωc y).val := by
  have hnot : e.fst - e.snd ∉ entrySet A := by
    rw [← neg_sub e.snd e.fst, hy]
    exact hA.neg_notMem_entrySet y.property
  refine ⟨rfl, ?_⟩
  rw [archFacePerm_apply, archdeaconRot_fst, archdeaconRot_snd]
  change (e.snd + (archdeaconLocalRot hA ωr ωc
    ⟨e.fst - e.snd, sub_ne_zero.mpr e.adj⟩).val) - e.snd = _
  rw [add_sub_cancel_left, coe_archdeaconLocalRot_of_notMem hA ωr ωc hnot]
  congr 1
  exact congrArg ωc (Subtype.ext (by rw [← hy]; exact neg_sub e.fst e.snd))

private lemma archFacePerm_step_notMem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (e : (⊤ : SimpleGraph G).Dart) (y : entrySet A)
    (hy : e.snd - e.fst = -y.val) :
    (archFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).fst = e.snd ∧
      (archFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).snd -
        (archFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) e).fst =
        -(ωr y).val := by
  have hmem : e.fst - e.snd ∈ entrySet A := by
    rw [← neg_sub e.snd e.fst, hy, neg_neg]
    exact y.property
  refine ⟨rfl, ?_⟩
  rw [archFacePerm_apply, archdeaconRot_fst, archdeaconRot_snd]
  change (e.snd + (archdeaconLocalRot hA ωr ωc
    ⟨e.fst - e.snd, sub_ne_zero.mpr e.adj⟩).val) - e.snd = _
  rw [add_sub_cancel_left, coe_archdeaconLocalRot_of_mem hA ωr ωc hmem]
  have hsub' : (⟨e.fst - e.snd, hmem⟩ : entrySet A) = y := by
    ext
    dsimp only
    rw [← neg_sub e.snd e.fst, hy, neg_neg]
  exact congrArg (fun u : entrySet A ↦ -(ωr u).val) hsub'

/-- Base vertex `.fst` along the `t`-th step of `archFacePerm` when `d.snd - d.fst ∈ entrySet A`
(column-sum boundary sequence). -/
theorem archFacePerm_pow_fst_of_mem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {d : (⊤ : SimpleGraph G).Dart}
    (ha : d.snd - d.fst ∈ entrySet A) (t : ℕ) :
    ((archFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) ^ t) d).fst =
      d.fst + ∑ s ∈ Finset.range t, ((ωc ^ s) ⟨d.snd - d.fst, ha⟩).val :=
  (dartPerm_pow_fst_and_sub _ ωc (fun y : entrySet A ↦ y.val)
    (archFacePerm_step_mem hA ωr ωc) rfl t).2

/-- Base vertex `.fst` along the `t`-th step of `archFacePerm` when `d.snd - d.fst ∉ entrySet A`
(reverse-row-sum boundary sequence). -/
theorem archFacePerm_pow_fst_of_notMem (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) {d : (⊤ : SimpleGraph G).Dart}
    (ha : d.snd - d.fst ∉ entrySet A) (t : ℕ) :
    ((archFacePerm (⊤ : SimpleGraph G) (archdeaconRot hA ωr ωc) ^ t) d).fst =
      d.fst - ∑ s ∈ Finset.range t, ((ωr ^ s) ⟨-(d.snd - d.fst),
        (hA.mem_or_neg_mem (sub_ne_zero.mpr d.adj.symm)).resolve_left ha⟩).val := by
  have h := (dartPerm_pow_fst_and_sub _ ωr (fun y : entrySet A ↦ -y.val)
    (archFacePerm_step_notMem hA ωr ωc) (x := ⟨-(d.snd - d.fst),
      neg_mem_of_notMem hA (sub_ne_zero.mpr d.adj.symm) ha⟩) (neg_neg _).symm t).2
  simpa [Finset.sum_neg_distrib, sub_eq_add_neg] using h

/-- Right translation `x ↦ x + g` as a graph automorphism of `(⊤ : SimpleGraph G)`. -/
def translationGraphIso {G : Type*} [AddGroup G] (g : G) :
    (⊤ : SimpleGraph G) ≃g (⊤ : SimpleGraph G) where
  toEquiv := Equiv.addRight g
  map_rel_iff' := by simp

/-- Evaluation of `translationGraphIso g` at `x`. -/
@[simp, grind =] lemma translationGraphIso_apply {G : Type*} [AddGroup G] (g x : G) :
    translationGraphIso g x = x + g := rfl

/-- Evaluation of `(translationGraphIso g).symm` at `x`. -/
@[simp, grind =] lemma translationGraphIso_symm_apply {G : Type*} [AddGroup G] (g x : G) :
    (translationGraphIso g).symm x = x - g :=
  (sub_eq_add_neg x g).symm

/-- Right translation commutes with `archdeaconRot hA ωr ωc`. -/
theorem translationGraphIso_comm_archdeaconRot (hA : IsQuasiHeffterArray A h k)
    (ωr ωc : Equiv.Perm (entrySet A)) (g : G) (d : (⊤ : SimpleGraph G).Dart) :
    (translationGraphIso g).toHom.mapDart (archdeaconRot hA ωr ωc d) =
      archdeaconRot hA ωr ωc ((translationGraphIso g).toHom.mapDart d) := by
  refine SimpleGraph.Dart.ext _ _ (Prod.ext rfl ?_)
  change (archdeaconRot hA ωr ωc d).snd + g =
    (archdeaconRot hA ωr ωc ((translationGraphIso g).toHom.mapDart d)).snd
  rw [archdeaconRot_snd, archdeaconRot_snd]
  set d' := (translationGraphIso g).toHom.mapDart d
  have hsub : (⟨d'.snd - d'.fst, sub_ne_zero.mpr d'.adj.symm⟩ : {x : G // x ≠ 0}) =
      ⟨d.snd - d.fst, sub_ne_zero.mpr d.adj.symm⟩ :=
    Subtype.ext (add_sub_add_right_eq_sub d.snd d.fst g)
  have hfst : d'.fst = d.fst + g := rfl
  rw [hsub, hfst, add_right_comm d.fst _ g]

/-- The translation action `g ↦ translationGraphIso g` on `(⊤ : SimpleGraph G)` is sharply
transitive on vertices. -/
theorem translationGraphIso_sharplyTransitive {G : Type*} [AddGroup G] :
    ∀ x y : G, ∃! g : G, translationGraphIso g x = y := by
  intro x y
  refine ⟨-x + y, add_neg_cancel_left x y, fun g hg ↦ ?_⟩
  exact eq_neg_add_of_add_eq hg

/-- Translation by `0 : G` is the identity graph isomorphism `RelIso.refl _`. -/
@[simp] lemma translationGraphIso_zero_apply {G : Type*} [AddGroup G] :
    translationGraphIso (0 : G) = RelIso.refl _ :=
  RelIso.ext fun x ↦ add_zero x

end FacialWalksAndDegrees

/-! ### 4. Simple-cycle boundary walks when `ωR` and `ωC` are simple -/

section SimpleCycleFaces

/-- Auxiliary `b`-step facial walk starting at `(SimpleGraph.rotationFacePerm H ρ ^ a) d`. -/
def faceWalkAux {V : Type*} (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart)
    (hρ : H.IsGraphRotation ρ) (d : H.Dart) (a : ℕ) :
    ∀ b : ℕ, H.Walk ((SimpleGraph.rotationFacePerm H ρ ^ a) d).fst
      ((SimpleGraph.rotationFacePerm H ρ ^ (a + b)) d).fst
  | 0 => SimpleGraph.Walk.nil
  | b + 1 =>
    let d_a := (SimpleGraph.rotationFacePerm H ρ ^ a) d
    have hfst : ((SimpleGraph.rotationFacePerm H ρ ^ (a + 1)) d).fst = d_a.snd := by
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact SimpleGraph.rotationFacePerm_fst hρ d_a
    SimpleGraph.Walk.cons d_a.adj
      ((faceWalkAux H ρ hρ d (a + 1) b).copy hfst (by rw [Nat.add_assoc, Nat.add_comm 1 b]))

private lemma length_faceWalkAux {V : Type*} (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart)
    (hρ : H.IsGraphRotation ρ) (d : H.Dart) (a b : ℕ) :
    (faceWalkAux H ρ hρ d a b).length = b := by
  induction b generalizing a with
  | zero => rfl
  | succ b ih => simp [faceWalkAux, ih]

private lemma support_faceWalkAux {V : Type*} (H : SimpleGraph V) (ρ : Equiv.Perm H.Dart)
    (hρ : H.IsGraphRotation ρ) (d : H.Dart) (a b : ℕ) :
    (faceWalkAux H ρ hρ d a b).support =
      (List.range (b + 1)).map (fun i ↦ ((SimpleGraph.rotationFacePerm H ρ ^ (a + i)) d).fst) := by
  induction b generalizing a with
  | zero => simp [faceWalkAux]
  | succ b ih =>
    rw [faceWalkAux, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_copy, ih (a + 1)]
    have hmap : (List.range (b + 2)).map
        (fun i ↦ ((SimpleGraph.rotationFacePerm H ρ ^ (a + i)) d).fst) =
      ((SimpleGraph.rotationFacePerm H ρ ^ a) d).fst ::
        (List.range (b + 1)).map
          (fun i ↦ ((SimpleGraph.rotationFacePerm H ρ ^ (a + 1 + i)) d).fst) := by
      rw [List.range_succ_eq_map, List.map_cons, add_zero, List.map_map]
      congr 1
      refine List.map_congr_left fun i _ ↦ ?_
      change ((SimpleGraph.rotationFacePerm H ρ ^ (a + (i + 1))) d).fst =
        ((SimpleGraph.rotationFacePerm H ρ ^ (a + 1 + i)) d).fst
      rw [Nat.add_assoc, Nat.add_comm 1 i]
    exact hmap.symm

private lemma facePerm_pow_degree_eq {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Equiv.Perm H.Dart) (d : H.Dart) :
    (SimpleGraph.rotationFacePerm H ρ ^
      SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d)) d = d := by
  rw [SimpleGraph.rotationFaceDegree_eq_minimalPeriod, Equiv.Perm.coe_pow]
  exact Function.iterate_minimalPeriod

/-- The closed boundary walk of length `rotationFaceDegree H ρ (rotationFaceOf H ρ d)` around
the face incident to `d`, walking along `SimpleGraph.faceCycleEquiv H ρ d`. -/
def faceBoundaryWalk {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Equiv.Perm H.Dart)
    (hρ : H.IsGraphRotation ρ) (d : H.Dart) : H.Walk d.fst d.fst :=
  (faceWalkAux H ρ hρ d 0
      (SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d))).copy
    (by rw [pow_zero, Equiv.Perm.one_apply]) (by rw [zero_add, facePerm_pow_degree_eq])

/-- The length of `faceBoundaryWalk H ρ hρ d` equals the face degree
`SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d)`. -/
@[simp] lemma length_faceBoundaryWalk {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (ρ : Equiv.Perm H.Dart)
    (hρ : H.IsGraphRotation ρ) (d : H.Dart) :
    (faceBoundaryWalk H ρ hρ d).length =
      SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d) := by
  rw [faceBoundaryWalk, SimpleGraph.Walk.length_copy, length_faceWalkAux]

/-- If the face degree is at least `3` and the base vertices
`(SimpleGraph.faceCycleEquiv H ρ d i).1.fst` along the face are pairwise distinct, then
`faceBoundaryWalk H ρ hρ d` is a simple cycle. -/
theorem isCycle_faceBoundaryWalk_of_injOn {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} [DecidableRel H.Adj] {ρ : Equiv.Perm H.Dart}
    (hρ : H.IsGraphRotation ρ) {d : H.Dart}
    (hdeg : 3 ≤ SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d))
    (hinj : Function.Injective fun i ↦ (SimpleGraph.faceCycleEquiv H ρ d i).val.fst) :
    (faceBoundaryWalk H ρ hρ d).IsCycle := by
  set L := SimpleGraph.rotationFaceDegree H ρ (SimpleGraph.rotationFaceOf H ρ d)
  have hL_pos : 0 < L := lt_of_lt_of_le (by decide : 0 < 3) hdeg
  have hL_succ : (L - 1) + 1 = L := Nat.sub_add_cancel hL_pos
  have haux_supp : ∀ m, m = L →
      (faceWalkAux H ρ hρ d 0 L).support = (faceWalkAux H ρ hρ d 0 m).support := by
    rintro m rfl; rfl
  have hsupp : (faceBoundaryWalk H ρ hρ d).support.tail =
      (List.range L).map (fun i ↦ ((SimpleGraph.rotationFacePerm H ρ ^ (1 + i)) d).fst) := by
    rw [faceBoundaryWalk, SimpleGraph.Walk.support_copy, haux_supp ((L - 1) + 1) hL_succ,
      faceWalkAux, SimpleGraph.Walk.support_cons, List.tail_cons, SimpleGraph.Walk.support_copy,
      support_faceWalkAux, hL_succ]
  have hnodup : (faceBoundaryWalk H ρ hρ d).support.tail.Nodup := by
    rw [hsupp]
    refine List.nodup_range.map_on fun i hi j hj hij ↦ ?_
    rw [List.mem_range] at hi hj
    have hne : NeZero L := ⟨hL_pos.ne'⟩
    have hper : (SimpleGraph.rotationFacePerm H ρ ^ L) d = d := facePerm_pow_degree_eq H ρ d
    have hstep : ∀ (k : ℕ) (hk : k < L),
        ((SimpleGraph.rotationFacePerm H ρ ^ (1 + k)) d).fst =
          (SimpleGraph.faceCycleEquiv H ρ d (finRotate L ⟨k, hk⟩)).val.fst := by
      intro k hk
      rw [SimpleGraph.faceCycleEquiv_apply]
      have hrot : (finRotate L ⟨k, hk⟩).val = (1 + k) % L := by
        rw [finRotate_apply, Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod, Nat.add_comm 1 k]
      rw [hrot]
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hk) with hlt | heq
      · rw [Nat.add_comm 1 k, Nat.mod_eq_of_lt hlt]
      · rw [Nat.add_comm 1 k, ← Nat.succ_eq_add_one, heq, Nat.mod_self, pow_zero,
          Equiv.Perm.one_apply, hper]
    rw [hstep i hi, hstep j hj] at hij
    exact congrArg Fin.val ((finRotate L).injective (hinj hij))
  have htail_path : (faceBoundaryWalk H ρ hρ d).tail.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    have hne : ¬ (faceBoundaryWalk H ρ hρ d).Nil :=
      SimpleGraph.Walk.not_nil_iff_lt_length.mpr (by rw [length_faceBoundaryWalk]; omega)
    rwa [SimpleGraph.Walk.support_tail_of_not_nil _ hne]
  exact SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨htail_path, by rw [length_faceBoundaryWalk]; exact hdeg⟩

private lemma partialSum_eq_partialSum_sub_one_add {G : Type*} [AddCommGroup G]
    {S : Finset G} (e : SetOrdering S) (hsum : ∑ x ∈ S, x = 0) (u : Fin S.card) :
    have : NeZero S.card := u.neZero
    partialSum e u = partialSum e (u - 1) + (e u).val := by
  have : NeZero S.card := u.neZero
  dsimp only
  have hpos : 0 < S.card := u.pos
  by_cases hu0 : u.val = 0
  · obtain rfl : u = 0 := Fin.ext hu0
    have hIic0 : Finset.Iic (0 : Fin S.card) = {0} := by
      ext i; simp
    have hps0 : partialSum e 0 = (e 0).val := by
      rw [partialSum_def, hIic0, Finset.sum_singleton]
    have hlast_val : ((0 : Fin S.card) - 1).val + 1 = S.card := by
      rw [Fin.val_sub, Fin.val_zero, Fin.coe_ofNat_eq_mod]
      rcases eq_or_ne S.card 1 with h1c | hne1
      · simp [h1c]
      · have h1lt : 1 < S.card := lt_of_le_of_ne hpos hne1.symm
        rw [Nat.mod_eq_of_lt h1lt, add_zero, Nat.mod_eq_of_lt (by omega)]
        omega
    rw [hps0, partialSum_eq_sum e hlast_val, hsum, zero_add]
  · have hu_pos : 0 < u.val := Nat.pos_of_ne_zero hu0
    have h1lt : 1 < S.card := lt_of_le_of_lt hu_pos u.isLt
    have hsub_val : (u - 1).val = u.val - 1 := by
      rw [Fin.val_sub, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt h1lt]
      have heq : S.card - 1 + u.val = (u.val - 1) + S.card := by omega
      rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hIic : Finset.Iic u = insert u (Finset.Iic (u - 1)) := by
      ext i
      simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, hsub_val]
      omega
    have hnot : u ∉ Finset.Iic (u - 1) := by
      simp only [Finset.mem_Iic, Fin.le_def, hsub_val]
      omega
    rw [partialSum_def, hIic, Finset.sum_insert hnot, ← partialSum_def, add_comm]

private lemma sum_cyclePerm_symm_range_eq {G : Type*} [AddCommGroup G]
    {S : Finset G} (e : SetOrdering S) (hsum : ∑ x ∈ S, x = 0) (r₀ : Fin S.card) :
    ∀ k : ℕ, (hk : k < S.card) →
      ∑ s ∈ Finset.range k, (e (((finRotate S.card).symm ^ s) r₀)).val =
        partialSum e r₀ - partialSum e (r₀ - ⟨k, hk⟩) := by
  have : NeZero S.card := r₀.neZero
  intro k
  induction k with
  | zero =>
    intro hk
    have h0 : (⟨0, hk⟩ : Fin S.card) = 0 := Fin.ext rfl
    rw [Finset.sum_range_zero, h0, sub_zero, sub_self]
  | succ k ih =>
    intro hk
    have hk' : k < S.card := Nat.lt_of_succ_lt hk
    have h1lt : 1 < S.card := lt_of_le_of_lt (Nat.succ_pos k) hk
    rw [Finset.sum_range_succ, ih hk']
    have hrot : ∀ (s : ℕ) (r : Fin S.card),
        ((finRotate S.card).symm ^ s) r =
          r - ⟨s % S.card, Nat.mod_lt s r.pos⟩ := by
      intro s
      induction s with
      | zero => intro r; simp
      | succ s ihs =>
        intro r
        rw [pow_succ', Equiv.Perm.mul_apply, ihs]
        have hstep : (finRotate S.card).symm (r - ⟨s % S.card, Nat.mod_lt s r.pos⟩) =
            (r - ⟨s % S.card, Nat.mod_lt s r.pos⟩) - 1 := by
          apply (finRotate S.card).injective
          rw [Equiv.apply_symm_apply, finRotate_apply, sub_add_cancel]
        rw [hstep, sub_sub]
        congr 1
        ext
        rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt h1lt, Fin.val_mk,
          Nat.mod_add_mod]
    have h1 : ((finRotate S.card).symm ^ k) r₀ = r₀ - ⟨k, hk'⟩ := by
      rw [hrot]
      congr 1
      exact Fin.ext (Nat.mod_eq_of_lt hk')
    have h2 : (r₀ - ⟨k, hk'⟩) - 1 = r₀ - ⟨k + 1, hk⟩ := by
      rw [sub_sub]
      congr 1
      ext
      rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt h1lt, Fin.val_mk, Fin.val_mk,
        Nat.mod_eq_of_lt hk]
    rw [h1, partialSum_eq_partialSum_sub_one_add e hsum (r₀ - ⟨k, hk'⟩), h2]
    abel

private lemma sum_cyclePerm_symm_range_injective {G : Type*} [AddCommGroup G]
    {S : Finset G} (e : SetOrdering S) (he : IsSimpleOrdering e)
    (hsum : ∑ x ∈ S, x = 0) (x₀ : S) :
    Function.Injective fun t : Fin S.card ↦
      ∑ s ∈ Finset.range t.val, (((cyclePerm e).symm ^ s) x₀).val := by
  have : NeZero S.card := (e.symm x₀).neZero
  have hpow : ∀ s : ℕ, ((cyclePerm e).symm ^ s) x₀ =
      e (((finRotate S.card).symm ^ s) (e.symm x₀)) := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, cyclePerm_symm_apply, Equiv.symm_apply_apply]
      change e (((finRotate S.card).symm * (finRotate S.card).symm ^ s) (e.symm x₀)) = _
      rw [← pow_succ']
  have hfun : (fun t : Fin S.card ↦
      ∑ s ∈ Finset.range t.val, (((cyclePerm e).symm ^ s) x₀).val) =
      fun t : Fin S.card ↦ partialSum e (e.symm x₀) - partialSum e (e.symm x₀ - t) := by
    ext t
    simp_rw [hpow]
    exact sum_cyclePerm_symm_range_eq e hsum (e.symm x₀) t.val t.isLt
  rw [hfun]
  exact (@sub_right_injective G _ (partialSum e (e.symm x₀))).comp
    ((isSimpleOrdering_iff.mp he).comp (@sub_right_injective (Fin S.card) _ (e.symm x₀)))

variable {m n h k : ℕ} {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
  {A : PartiallyFilledArray m n G}

/-- Length of `faceBoundaryWalk` under `archdeaconRot` when `d.snd - d.fst ∈ entrySet A`. -/
lemma length_faceBoundaryWalk_archdeaconRot_of_mem (hA : IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i))
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j))
    (hcompat : IsCompatibleOrdering (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
    {d : (⊤ : SimpleGraph G).Dart} (ha : d.snd - d.fst ∈ entrySet A) :
    (faceBoundaryWalk (⊤ : SimpleGraph G)
      (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
      (isGraphRotation_archdeaconRot hA.1 hcompat) d).length = h := by
  rw [length_faceBoundaryWalk, rotationFaceDegree_archdeaconRot_of_mem hA ωR ωC ha]

/-- Length of `faceBoundaryWalk` under `archdeaconRot` when `d.snd - d.fst ∉ entrySet A`. -/
lemma length_faceBoundaryWalk_archdeaconRot_of_notMem (hA : IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i))
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j))
    (hcompat : IsCompatibleOrdering (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
    {d : (⊤ : SimpleGraph G).Dart} (ha : d.snd - d.fst ∉ entrySet A) :
    (faceBoundaryWalk (⊤ : SimpleGraph G)
      (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
      (isGraphRotation_archdeaconRot hA.1 hcompat) d).length = k := by
  rw [length_faceBoundaryWalk, rotationFaceDegree_archdeaconRot_of_notMem hA ωR ωC ha]

/-- When `ωr` and `ωc` are compatible and all row and column orderings `ωR` and `ωC` are simple,
every face boundary walk of `archdeaconRot` is a simple cycle. -/
theorem isCycle_faceBoundaryWalk_archdeaconRot (hA : IsHeffterArray A h k)
    (ωR : ∀ i : Fin m, SetOrdering (rowEntrySet A i))
    (ωC : ∀ j : Fin n, SetOrdering (colEntrySet A j))
    (hcompat : IsCompatibleOrdering (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
    (hR : ∀ i : Fin m, IsSimpleOrdering (ωR i))
    (hC : ∀ j : Fin n, IsSimpleOrdering (ωC j))
    (d : (⊤ : SimpleGraph G).Dart) :
    (faceBoundaryWalk (⊤ : SimpleGraph G)
      (archdeaconRot hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC))
      (isGraphRotation_archdeaconRot hA.1 hcompat) d).IsCycle := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton G :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hA.1.card_group_eq]; simp)
    exact absurd (Subsingleton.elim d.fst d.snd) d.adj
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hsub : Subsingleton G :=
      Fintype.card_le_one_iff_subsingleton.mp (by rw [hA.1.card_group_eq]; simp)
    exact absurd (Subsingleton.elim d.fst d.snd) d.adj
  have hthree := hA.three_le_of_pos hn hk
  by_cases ha : d.snd - d.fst ∈ entrySet A
  · have hdeg := rotationFaceDegree_archdeaconRot_of_mem hA ωR ωC ha
    refine isCycle_faceBoundaryWalk_of_injOn (isGraphRotation_archdeaconRot hA.1 hcompat)
      (by rw [hdeg]; exact hthree.1) ?_
    obtain ⟨i, _, hi⟩ :=
      Finset.mem_biUnion.mp (Eq.mp (congrArg (_ ∈ ·) hA.1.biUnion_rowEntrySet.symm) ha)
    have hinj := sum_cyclePerm_symm_range_injective (ωR i) (hR i)
      (hA.sum_rowEntrySet i) ⟨d.snd - d.fst, hi⟩
    have hpow : ∀ s : ℕ, (((rowPerm hA.1 ωR).symm ^ s) ⟨d.snd - d.fst, ha⟩).val =
        (((cyclePerm (ωR i)).symm ^ s) ⟨d.snd - d.fst, hi⟩).val := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        have hmem : (((rowPerm hA.1 ωR).symm ^ s) ⟨d.snd - d.fst, ha⟩).val ∈ rowEntrySet A i :=
          ih ▸ (((cyclePerm (ωR i)).symm ^ s) ⟨d.snd - d.fst, hi⟩).property
        rw [coe_rowPerm_symm_apply_of_mem hA.1 ωR hmem]
        congr 2
        exact Subtype.ext ih
    intro t₁ t₂ ht
    dsimp only at ht
    rw [SimpleGraph.faceCycleEquiv_apply, SimpleGraph.faceCycleEquiv_apply,
      rotationFacePerm_archdeaconRot_pow_fst_of_mem hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC) ha,
      rotationFacePerm_archdeaconRot_pow_fst_of_mem hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC) ha]
      at ht
    simp only [hpow] at ht
    have ht' := add_left_cancel ht
    let e := finCongr (hdeg.trans (hA.1.card_rowEntrySet i).symm)
    exact e.injective (hinj ht')
  · have hdeg := rotationFaceDegree_archdeaconRot_of_notMem hA ωR ωC ha
    refine isCycle_faceBoundaryWalk_of_injOn (isGraphRotation_archdeaconRot hA.1 hcompat)
      (by rw [hdeg]; exact hthree.2) ?_
    have hna : -(d.snd - d.fst) ∈ entrySet A :=
      neg_mem_of_notMem hA.1 (sub_ne_zero.mpr d.adj.symm) ha
    obtain ⟨j, _, hj⟩ :=
      Finset.mem_biUnion.mp (Eq.mp (congrArg (_ ∈ ·) hA.1.biUnion_colEntrySet.symm) hna)
    have hinj := sum_cyclePerm_symm_range_injective (ωC j) (hC j)
      (hA.sum_colEntrySet j) ⟨-(d.snd - d.fst), hj⟩
    have hpow : ∀ s : ℕ, (((colPerm hA.1 ωC).symm ^ s) ⟨-(d.snd - d.fst), hna⟩).val =
        (((cyclePerm (ωC j)).symm ^ s) ⟨-(d.snd - d.fst), hj⟩).val := by
      intro s
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', Equiv.Perm.mul_apply]
        have hmem : (((colPerm hA.1 ωC).symm ^ s) ⟨-(d.snd - d.fst), hna⟩).val ∈
            colEntrySet A j :=
          ih ▸ (((cyclePerm (ωC j)).symm ^ s) ⟨-(d.snd - d.fst), hj⟩).property
        rw [coe_colPerm_symm_apply_of_mem hA.1 ωC hmem]
        congr 2
        exact Subtype.ext ih
    intro t₁ t₂ ht
    dsimp only at ht
    rw [SimpleGraph.faceCycleEquiv_apply, SimpleGraph.faceCycleEquiv_apply,
      rotationFacePerm_archdeaconRot_pow_fst_of_notMem hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC) ha,
      rotationFacePerm_archdeaconRot_pow_fst_of_notMem hA.1 (rowPerm hA.1 ωR) (colPerm hA.1 ωC) ha]
      at ht
    simp only [hpow] at ht
    have ht' := (@sub_right_injective G _ d.fst) ht
    let e := finCongr (hdeg.trans (hA.1.card_colEntrySet j).symm)
    exact e.injective (hinj ht')

end SimpleCycleFaces

end HeffterArray
