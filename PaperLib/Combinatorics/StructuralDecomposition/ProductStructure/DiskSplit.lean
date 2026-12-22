module

public import PaperLib.Combinatorics.StructuralDecomposition.NearTriangulation
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMap

import TauCeti.GroupTheory.Perm.OrbitCount.Basic
import TauCeti.GroupTheory.Perm.SwapFactors

/-!
# Combinatorial Disks and Signed Sperner Lemmas on Plane Triangulations

This module develops combinatorial disks, interior/boundary separation, and signed-Sperner
double-counting lemmas on a finite `SimpleGraph.PlanarMap`:

1. **Combinatorial Disks (`PaperLib.ProductStructure.Disk`)**:
   a nonempty subset `K` of faces of a `PlanarMap M` with nonempty boundary, connected dual,
   Euler characteristic `2` (`TauCeti.dartEulerChar (faceOn M K) (intSwap M K) = 2`), and a
   single simple boundary cycle of boundary darts `bdyDarts M K`.
2. **Interior/Boundary Separation**:
   every strictly interior vertex has all incident darts inside `K`
   (`mem_intDarts_of_fst_intVerts`), every neighbor of a strictly interior vertex lies in
   `vertsOf M K` (`mem_vertsOf_of_adj_intVerts`), any vertex outside `bdyVerts` touching an
   outside face lies completely outside `K` (`not_mem_vertsOf_of_outside`), and all darts
   leaving a strictly interior vertex form a single `psi M K`-orbit disjoint from `bdyDarts M K`
   (`psi_sameCycle_intVerts`, `psi_not_mem_bdy_of_intVerts`).
3. **Signed Sperner Lemmas**:
   - `exists_rainbow_face_three_of_tri` (and `exists_rainbow_face_three`): `3`-color signed
     Sperner lemma by interior-edge cancellation.
   - `exists_nonconsec_rainbow_face_five_of_tri` (and `exists_nonconsec_rainbow_face_five`):
     `5`-color pentagram signed Sperner lemma (`delta5 ∈ {-2, -1, 0, 1, 2}`) guaranteeing a face
     whose three vertices receive a non-consecutive triple `{i, i + 1, i + 3}` in `Fin 5`.

## References

* V. Dujmović, G. Joret, P. Micek, P. Morin, T. Ueckerdt, and D. R. Wood,
  "Planar graphs have bounded queue-number", *J. ACM* **67** (2020), no. 4, Art. 22.
* T. Ueckerdt, D. R. Wood, and W. Yi,
  "An improved planar graph product structure theorem",
  *Electron. J. Combin.* **29** (2022), no. 2, Paper No. 2.51.
* Sergey Pupyrev, *A Gap in the 42-Queue Layout Algorithm for Planar Graphs*, arXiv:2608.05508
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.ProductStructure

open Equiv Equiv.Perm SimpleGraph

universe u

local instance instFiniteDart {V : Type u} [Finite V] {T : SimpleGraph V} : Finite T.Dart :=
  Finite.of_injective (fun d : T.Dart ↦ d.toProd) (fun _ _ h ↦ Dart.ext _ _ h)

/-! ### 1. Faces, Face-Subsets, and Boundary/Interior Permutations -/

section FaceBasic

variable {V : Type u} {T : SimpleGraph V}

/-- The type of faces (orbits of `M.facePerm`) of a planar map `M`. -/
@[expose] def Face (M : PlanarMap T) : Type u :=
  Quotient (SameCycle.setoid M.facePerm)

/-- The face containing a dart `d`. -/
@[expose] def faceOf (M : PlanarMap T) (d : T.Dart) : Face M :=
  Quotient.mk (SameCycle.setoid M.facePerm) d

theorem faceOf_eq_iff (M : PlanarMap T) {d₁ d₂ : T.Dart} :
    faceOf M d₁ = faceOf M d₂ ↔ M.facePerm.SameCycle d₁ d₂ :=
  Quotient.eq

theorem faceOf_facePerm (M : PlanarMap T) (d : T.Dart) :
    faceOf M (M.facePerm d) = faceOf M d :=
  (Quotient.sound (show M.facePerm.SameCycle d (M.facePerm d) from ⟨1, by simp⟩)).symm

theorem faceOf_facePerm_pow (M : PlanarMap T) (d : T.Dart) (k : ℕ) :
    faceOf M ((M.facePerm ^ k) d) = faceOf M d :=
  (Quotient.sound (show M.facePerm.SameCycle d ((M.facePerm ^ k) d) from
    ⟨(k : ℤ), by simp⟩)).symm

theorem faceOf_rot (M : PlanarMap T) (d : T.Dart) :
    faceOf M (M.rot d) = faceOf M d.symm := by
  have h : M.rot d = M.facePerm d.symm := by
    rw [M.facePerm_def, Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]
  rw [h, faceOf_facePerm]

/-- The subtype of darts lying on faces in `K`. -/
@[expose] def DartIn (M : PlanarMap T) (K : Finset (Face M)) : Type u :=
  {d : T.Dart // faceOf M d ∈ K}

/-- Restriction of `M.facePerm` to `DartIn M K`. -/
def faceOn (M : PlanarMap T) (K : Finset (Face M)) : Perm (DartIn M K) :=
  M.facePerm.subtypePerm fun d ↦ by
    rw [faceOf_facePerm]

@[simp]
theorem faceOn_apply_val (M : PlanarMap T) (K : Finset (Face M)) (a : DartIn M K) :
    (faceOn M K a).val = M.facePerm a.val := by
  unfold faceOn; rfl

/-- Involution on `DartIn M K` swapping each interior dart with its reverse and fixing boundary
darts. -/
noncomputable def intSwap (M : PlanarMap T) (K : Finset (Face M)) : Perm (DartIn M K) := by
  classical
  exact
    { toFun := fun a ↦ if h : faceOf M a.val.symm ∈ K then ⟨a.val.symm, h⟩ else a
      invFun := fun a ↦ if h : faceOf M a.val.symm ∈ K then ⟨a.val.symm, h⟩ else a
      left_inv := fun a ↦ by
        rcases a with ⟨d, hd⟩
        by_cases h : faceOf M d.symm ∈ K
        · simp [h, hd]; rfl
        · simp [h]; rfl
      right_inv := fun a ↦ by
        rcases a with ⟨d, hd⟩
        by_cases h : faceOf M d.symm ∈ K
        · simp [h, hd]; rfl
        · simp [h]; rfl }

theorem intSwap_apply_of_int (M : PlanarMap T) (K : Finset (Face M)) (a : DartIn M K)
    (h : faceOf M a.val.symm ∈ K) : (intSwap M K a).val = a.val.symm := by
  classical
  simp [intSwap, h]

theorem intSwap_apply_of_bdy (M : PlanarMap T) (K : Finset (Face M)) (a : DartIn M K)
    (h : faceOf M a.val.symm ∉ K) : intSwap M K a = a := by
  classical
  simp [intSwap, h]

theorem intSwap_sq (M : PlanarMap T) (K : Finset (Face M)) :
    intSwap M K * intSwap M K = 1 := by
  ext a
  by_cases h : faceOf M a.val.symm ∈ K
  · have h1 : (intSwap M K a).val = a.val.symm := intSwap_apply_of_int M K a h
    have h2 : faceOf M (intSwap M K a).val.symm ∈ K := by
      rw [h1, Dart.symm_symm]; exact a.property
    rw [Perm.mul_apply, Perm.one_apply]
    exact Subtype.ext ((intSwap_apply_of_int M K (intSwap M K a) h2).trans (by rw [h1]; simp))
  · rw [Perm.mul_apply, intSwap_apply_of_bdy M K a h, intSwap_apply_of_bdy M K a h, Perm.one_apply]

/-- The vertex/boundary-walk permutation `faceOn M K * intSwap M K` on `DartIn M K`:
acts as `M.rot` on interior darts and as `M.facePerm` on boundary darts. -/
noncomputable def psi (M : PlanarMap T) (K : Finset (Face M)) : Perm (DartIn M K) :=
  faceOn M K * intSwap M K

theorem psi_eq_faceOn_mul_intSwap (M : PlanarMap T) (K : Finset (Face M)) :
    psi M K = faceOn M K * intSwap M K := by
  rfl

theorem psi_apply_of_int (M : PlanarMap T) (K : Finset (Face M)) (a : DartIn M K)
    (h : faceOf M a.val.symm ∈ K) : (psi M K a).val = M.rot a.val := by
  rw [psi, Perm.mul_apply, faceOn_apply_val, intSwap_apply_of_int M K a h]
  rw [M.facePerm_def, Perm.mul_apply, dartSymmPerm_apply, Dart.symm_symm]

theorem psi_apply_of_bdy (M : PlanarMap T) (K : Finset (Face M)) (a : DartIn M K)
    (h : faceOf M a.val.symm ∉ K) : (psi M K a).val = M.facePerm a.val := by
  rw [psi, Perm.mul_apply, intSwap_apply_of_bdy M K a h, faceOn_apply_val]

end FaceBasic

section DiskDefs

variable {V : Type u} [Finite V] {T : SimpleGraph V}

noncomputable instance instFintypeFace (M : PlanarMap T) : Fintype (Face M) := by
  classical
  have : Finite (Face M) := Quotient.finite _
  exact Fintype.ofFinite (Face M)

noncomputable instance instFintypeDartIn (M : PlanarMap T) (K : Finset (Face M)) :
    Fintype (DartIn M K) := by
  classical
  have : Finite (DartIn M K) := Subtype.finite
  exact Fintype.ofFinite (DartIn M K)

/-- The finite set of all darts lying on faces in `K`. -/
noncomputable def dartsOf (M : PlanarMap T) (K : Finset (Face M)) : Finset T.Dart := by
  classical
  let _ : Fintype T.Dart := Fintype.ofFinite T.Dart
  exact Finset.univ.filter fun d ↦ faceOf M d ∈ K

/-- The finite set of darts lying on a single face `f`. -/
noncomputable def faceDarts (M : PlanarMap T) (f : Face M) : Finset T.Dart := by
  classical
  let _ : Fintype T.Dart := Fintype.ofFinite T.Dart
  exact Finset.univ.filter fun d ↦ faceOf M d = f

/-- The finite set of boundary darts of `K`: darts on a face in `K` whose opposite dart lies
outside `K`. -/
noncomputable def bdyDarts (M : PlanarMap T) (K : Finset (Face M)) : Finset T.Dart := by
  classical
  let _ : Fintype T.Dart := Fintype.ofFinite T.Dart
  exact Finset.univ.filter fun d ↦ faceOf M d ∈ K ∧ faceOf M d.symm ∉ K

/-- The finite set of interior darts of `K`: darts on a face in `K` whose opposite dart also lies
in `K`. -/
noncomputable def intDarts (M : PlanarMap T) (K : Finset (Face M)) : Finset T.Dart := by
  classical
  let _ : Fintype T.Dart := Fintype.ofFinite T.Dart
  exact Finset.univ.filter fun d ↦ faceOf M d ∈ K ∧ faceOf M d.symm ∈ K

@[simp]
theorem mem_dartsOf_iff (M : PlanarMap T) (K : Finset (Face M)) (d : T.Dart) :
    d ∈ dartsOf M K ↔ faceOf M d ∈ K := by
  classical
  simp [dartsOf]

@[simp]
theorem mem_faceDarts_iff (M : PlanarMap T) (f : Face M) (d : T.Dart) :
    d ∈ faceDarts M f ↔ faceOf M d = f := by
  classical
  simp [faceDarts]

@[simp]
theorem mem_bdyDarts_iff (M : PlanarMap T) (K : Finset (Face M)) (d : T.Dart) :
    d ∈ bdyDarts M K ↔ faceOf M d ∈ K ∧ faceOf M d.symm ∉ K := by
  classical
  simp [bdyDarts]

@[simp]
theorem mem_intDarts_iff (M : PlanarMap T) (K : Finset (Face M)) (d : T.Dart) :
    d ∈ intDarts M K ↔ faceOf M d ∈ K ∧ faceOf M d.symm ∈ K := by
  classical
  simp [intDarts]

theorem intDarts_symm {M : PlanarMap T} {K : Finset (Face M)} {d : T.Dart}
    (hd : d ∈ intDarts M K) : d.symm ∈ intDarts M K := by
  rw [mem_intDarts_iff] at hd ⊢
  exact ⟨hd.2, by simpa using hd.1⟩

/-- Vertices incident to at least one face in `K`. -/
def vertsOf (M : PlanarMap T) (K : Finset (Face M)) : Set V :=
  {v : V | ∃ d : T.Dart, faceOf M d ∈ K ∧ d.fst = v}

/-- Vertices occurring as tails of boundary darts of `K`. -/
def bdyVerts (M : PlanarMap T) (K : Finset (Face M)) : Set V :=
  {v : V | ∃ d : T.Dart, d ∈ bdyDarts M K ∧ d.fst = v}

/-- Strictly interior vertices of `K`. -/
def intVerts (M : PlanarMap T) (K : Finset (Face M)) : Set V :=
  vertsOf M K \ bdyVerts M K

omit [Finite V] in
theorem mem_vertsOf_iff (M : PlanarMap T) (K : Finset (Face M)) (v : V) :
    v ∈ vertsOf M K ↔ ∃ d : T.Dart, faceOf M d ∈ K ∧ d.fst = v :=
  Iff.rfl

theorem mem_bdyVerts_iff (M : PlanarMap T) (K : Finset (Face M)) (v : V) :
    v ∈ bdyVerts M K ↔ ∃ d : T.Dart, d ∈ bdyDarts M K ∧ d.fst = v :=
  Iff.rfl

@[simp]
theorem mem_intVerts_iff (M : PlanarMap T) (K : Finset (Face M)) (v : V) :
    v ∈ intVerts M K ↔ v ∈ vertsOf M K ∧ v ∉ bdyVerts M K :=
  Iff.rfl

theorem bdyVerts_subset_vertsOf (M : PlanarMap T) (K : Finset (Face M)) :
    bdyVerts M K ⊆ vertsOf M K := by
  rintro v ⟨d, hd, rfl⟩
  exact ⟨d, ((mem_bdyDarts_iff M K d).mp hd).1, rfl⟩

/-- A combinatorial triangulated **disk** inside a planar map `M`: a nonempty face set `faces`
with connected dual, Euler characteristic `2`, and a single simple boundary cycle. -/
structure Disk (M : PlanarMap T) where
  /-- The finite set of faces forming the disk. -/
  faces : Finset (Face M)
  /-- The disk contains at least one face. -/
  nonempty : faces.Nonempty
  /-- The boundary is nonempty. -/
  bdy_nonempty : (bdyDarts M faces).Nonempty
  /-- The dual graph on `faces` is connected. -/
  dual_connected :
    Nat.card (MulAction.orbitRel.Quotient
      (Subgroup.closure ({faceOn M faces, intSwap M faces} :
        Set (Perm (DartIn M faces))))
      (DartIn M faces)) = 1
  /-- The disk has Euler characteristic `2`. -/
  euler_eq_two : TauCeti.dartEulerChar (faceOn M faces) (intSwap M faces) = 2
  /-- All boundary darts belong to a single cycle of `psi M faces`. -/
  bdy_sameCycle : ∀ a b : DartIn M faces,
    a.val ∈ bdyDarts M faces → b.val ∈ bdyDarts M faces → (psi M faces).SameCycle a b
  /-- Distinct boundary darts have distinct tails (so the boundary is a simple cycle). -/
  bdy_fst_inj : ∀ d₁ d₂ : T.Dart,
    d₁ ∈ bdyDarts M faces → d₂ ∈ bdyDarts M faces → d₁.fst = d₂.fst → d₁ = d₂

end DiskDefs

/-! ### 2. Interior/Boundary Separation Lemmas -/

section Separation

variable {V : Type u} [Finite V] {T : SimpleGraph V}

/-- If a vertex `v` is not in `bdyVerts M K` and has one incident dart on a face of `K`, then
every dart starting at `v` is an interior dart of `K`. -/
theorem mem_intDarts_of_not_mem_bdyVerts {M : PlanarMap T} {K : Finset (Face M)}
    {v : V} (hv_in : v ∈ vertsOf M K) (hv_nb : v ∉ bdyVerts M K)
    {d : T.Dart} (hd : d.fst = v) : d ∈ intDarts M K := by
  obtain ⟨d₀, hd₀_mem, hd₀_fst⟩ := hv_in
  have hstep : ∀ x : T.Dart, x.fst = v → faceOf M x ∈ K →
      (M.rot x).fst = v ∧ faceOf M (M.rot x) ∈ K := by
    intro x hxf hxK
    have hnb : x ∉ bdyDarts M K := fun hb ↦ hv_nb ⟨x, hb, hxf⟩
    have hsymm : faceOf M x.symm ∈ K := by
      by_contra hns
      exact hnb ((mem_bdyDarts_iff M K x).mpr ⟨hxK, hns⟩)
    refine ⟨?_, ?_⟩
    · rw [M.rot_fst]; exact hxf
    · rw [faceOf_rot]; exact hsymm
  have hpow : ∀ n : ℕ, ((M.rot ^ n) d₀).fst = v ∧ faceOf M ((M.rot ^ n) d₀) ∈ K := by
    intro n
    induction n with
    | zero => simpa using ⟨hd₀_fst, hd₀_mem⟩
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact hstep _ ih.1 ih.2
  obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq d₀ d (hd₀_fst.trans hd.symm)).exists_nat_pow_eq
  have hdK : faceOf M d ∈ K := hk ▸ (hpow k).2
  have hds : faceOf M d.symm ∈ K := by
    by_contra hns
    exact hv_nb ⟨d, (mem_bdyDarts_iff M K d).mpr ⟨hdK, hns⟩, hd⟩
  exact (mem_intDarts_iff M K d).mpr ⟨hdK, hds⟩

/-- **Disk-Separation Lemma**: if `v ∉ bdyVerts M K` and `v` lies on some face outside `K`, then
`v ∉ vertsOf M K`. -/
theorem not_mem_vertsOf_of_outside {M : PlanarMap T} {K : Finset (Face M)}
    {v : V} (hv_nb : v ∉ bdyVerts M K) {d : T.Dart} (hd_fst : d.fst = v)
    (hd_out : faceOf M d ∉ K) : v ∉ vertsOf M K := by
  intro hv_in
  have hint := mem_intDarts_of_not_mem_bdyVerts hv_in hv_nb hd_fst
  exact hd_out ((mem_intDarts_iff M K d).mp hint).1

/-- Every neighbor of a strictly interior vertex `v ∈ intVerts M K` lies in `vertsOf M K`. -/
theorem mem_vertsOf_of_adj_intVerts {M : PlanarMap T} {K : Finset (Face M)}
    {v w : V} (hv : v ∈ intVerts M K) (hadj : T.Adj v w) : w ∈ vertsOf M K := by
  let d : T.Dart := ⟨(v, w), hadj⟩
  have hint : d ∈ intDarts M K := mem_intDarts_of_not_mem_bdyVerts hv.1 hv.2 rfl
  exact ⟨d.symm, ((mem_intDarts_iff M K d).mp hint).2, rfl⟩

/-- Every dart whose tail is a strictly interior vertex of `K` is an interior dart of `K`. -/
theorem mem_intDarts_of_fst_intVerts {M : PlanarMap T} {K : Finset (Face M)}
    {d : T.Dart} (hd : d.fst ∈ intVerts M K) : d ∈ intDarts M K :=
  mem_intDarts_of_not_mem_bdyVerts hd.1 hd.2 rfl

/-- On any strictly interior vertex `v ∈ intVerts M K`, `psi M K` preserves the fiber
`{a : DartIn M K | a.1.fst = v}` and acts as a single transitive cycle on it. -/
theorem psi_sameCycle_intVerts {M : PlanarMap T} {K : Finset (Face M)}
    {a b : DartIn M K} (ha : a.val.fst ∈ intVerts M K) (hab : a.val.fst = b.val.fst) :
    (psi M K).SameCycle a b := by
  have hpow : ∀ n : ℕ, ((psi M K ^ n) a).val = (M.rot ^ n) a.val := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      have hfst : ((psi M K ^ n) a).val.fst = a.val.fst := by
        rw [ih]
        clear ih
        induction n with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ', Perm.mul_apply, M.rot_fst, ihm]
      have hint : ((psi M K ^ n) a).val ∈ intDarts M K :=
        mem_intDarts_of_fst_intVerts (hfst ▸ ha)
      rw [psi_apply_of_int M K _ ((mem_intDarts_iff M K _).mp hint).2, ih]
  obtain ⟨k, hk⟩ := (M.sameCycle_of_fst_eq a.val b.val hab).exists_nat_pow_eq
  refine ⟨(k : ℤ), Subtype.ext ?_⟩
  rw [zpow_natCast, hpow k, hk]

theorem psi_not_mem_bdy_of_intVerts {M : PlanarMap T} {K : Finset (Face M)}
    {a b : DartIn M K} (ha : a.val.fst ∈ intVerts M K) (hsc : (psi M K).SameCycle a b) :
    b.val.fst = a.val.fst ∧ b.val ∉ bdyDarts M K := by
  obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
  have hpow : ∀ n : ℕ, ((psi M K ^ n) a).val.fst = a.val.fst := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      have hint : ((psi M K ^ n) a).val ∈ intDarts M K :=
        mem_intDarts_of_fst_intVerts (ih ▸ ha)
      rw [psi_apply_of_int M K _ ((mem_intDarts_iff M K _).mp hint).2, M.rot_fst, ih]
  have hfst : b.val.fst = a.val.fst := by rw [← hk]; exact hpow k
  refine ⟨hfst, fun hb ↦ ha.2 ⟨b.val, hb, hfst⟩⟩

end Separation

/-! ### 3. Signed Sperner Lemmas (3-Color and 5-Color Pentagram) -/

section SpernerWeights

variable {V : Type u} {T : SimpleGraph V}

/-- Signed `(0 → 1)` weight for the `3`-color Sperner lemma. -/
def spernerWeight3 (c : V → Fin 3) (d : T.Dart) : ℤ :=
  if c d.fst = 0 ∧ c d.snd = 1 then 1
  else if c d.fst = 1 ∧ c d.snd = 0 then -1
  else 0

theorem spernerWeight3_symm (c : V → Fin 3) (d : T.Dart) :
    spernerWeight3 c d.symm = -spernerWeight3 c d := by
  unfold spernerWeight3
  have h1 : d.symm.fst = d.snd := rfl
  have h2 : d.symm.snd = d.fst := rfl
  rw [h1, h2]
  generalize c d.fst = x
  generalize c d.snd = y
  fin_cases x <;> fin_cases y <;> decide

/-- Cyclic step in `Fin 5` taking values in `{-2, -1, 0, 1, 2}` for the pentagram Sperner lemma. -/
def delta5 (a b : Fin 5) : ℤ :=
  match (b - a : Fin 5).val with
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => -2
  | _ => -1

theorem delta5_antisymm (a b : Fin 5) : delta5 b a = -delta5 a b := by
  fin_cases a <;> fin_cases b <;> decide

/-- Signed pentagram weight on darts for a `5`-coloring `c : V → Fin 5`. -/
def spernerWeight5 (c : V → Fin 5) (d : T.Dart) : ℤ :=
  delta5 (c d.fst) (c d.snd)

theorem spernerWeight5_symm (c : V → Fin 5) (d : T.Dart) :
    spernerWeight5 c d.symm = -spernerWeight5 c d :=
  delta5_antisymm (c d.fst) (c d.snd)

end SpernerWeights

section SignedSperner

variable {V : Type u} [Finite V] {T : SimpleGraph V}

omit [Finite V] in
/-- In a triangulated planar map, the three darts of any face are pairwise distinct
(without requiring `2`-connectivity). -/
theorem face_darts_pairwise_ne_of_tri {M : PlanarMap T}
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d : T.Dart) :
    d ≠ M.facePerm d ∧ M.facePerm d ≠ (M.facePerm ^ 2) d ∧ d ≠ (M.facePerm ^ 2) d := by
  have hstep : ∀ x : T.Dart, x ≠ M.facePerm x := by
    rintro ⟨⟨u, v⟩, huv⟩ h
    have hfst := congrArg (fun z : T.Dart ↦ z.fst) h
    rw [M.facePerm_fst] at hfst
    exact T.ne_of_adj huv hfst
  refine ⟨hstep d, fun h ↦ hstep (M.facePerm d) ?_, fun h ↦ hstep d ?_⟩
  · rw [pow_two, Perm.mul_apply] at h
    exact h
  · have h' := congrArg M.facePerm h
    have h3 : M.facePerm ((M.facePerm ^ 2) d) = d := by
      change (M.facePerm * M.facePerm ^ 2) d = d
      rw [← pow_succ', htri]
    exact (h'.trans h3).symm

/-- Helper: in a triangulated planar map, the three darts of a face `f` are pairwise distinct.
See `face_darts_pairwise_ne_of_tri` for the strengthened form without `h2`. -/
theorem face_darts_pairwise_ne {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d : T.Dart) :
    d ≠ M.facePerm d ∧ M.facePerm d ≠ (M.facePerm ^ 2) d ∧ d ≠ (M.facePerm ^ 2) d :=
  (fun (_ : Finite V) (_ : T.IsVertexConnected 2) ↦
    face_darts_pairwise_ne_of_tri htri d) inferInstance h2

/-- Helper: antisymmetric edge weights cancel on interior darts, so the sum over all darts in `K`
equals the sum over boundary darts `bdyDarts M K`. -/
theorem sum_dartsOf_eq_sum_bdyDarts {M : PlanarMap T} (K : Finset (Face M))
    (w : T.Dart → ℤ) (hsymm : ∀ d : T.Dart, w d.symm = -w d) :
    ∑ d ∈ dartsOf M K, w d = ∑ d ∈ bdyDarts M K, w d := by
  classical
  have hpart : dartsOf M K = bdyDarts M K ∪ intDarts M K := by
    ext d; simp [mem_dartsOf_iff, mem_bdyDarts_iff, mem_intDarts_iff]; tauto
  have hdisj : Disjoint (bdyDarts M K) (intDarts M K) := by
    rw [Finset.disjoint_left]
    intro d hb hi
    rw [mem_bdyDarts_iff] at hb; rw [mem_intDarts_iff] at hi
    exact hb.2 hi.2
  rw [hpart, Finset.sum_union hdisj]
  have hint_zero : ∑ d ∈ intDarts M K, w d = 0 := by
    have hbij : ∑ d ∈ intDarts M K, w d = ∑ d ∈ intDarts M K, w d.symm := by
      refine Finset.sum_bij (fun d _ ↦ d.symm) (fun _ hd ↦ intDarts_symm hd)
        (fun _ _ _ _ h ↦ by simpa using congrArg Dart.symm h)
        (fun d hd ↦ ⟨d.symm, intDarts_symm hd, by simp⟩) (fun _ _ ↦ rfl)
    have hneg : ∑ d ∈ intDarts M K, w d.symm = -(∑ d ∈ intDarts M K, w d) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ hsymm d
    omega
  omega

/-- Helper: decomposing a dart sum over `K` into a sum over faces `f ∈ K` of the face dart sums. -/
theorem sum_dartsOf_eq_sum_faces {M : PlanarMap T} (K : Finset (Face M)) (w : T.Dart → ℤ) :
    ∑ d ∈ dartsOf M K, w d = ∑ f ∈ K, ∑ d ∈ faceDarts M f, w d := by
  classical
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := dartsOf M K) (t := K) (g := faceOf M) (f := w)
    (fun d hd ↦ (mem_dartsOf_iff M K d).mp hd)
  rw [← hfiber]
  refine Finset.sum_congr rfl fun f hf ↦ Finset.sum_congr ?_ (fun _ _ ↦ rfl)
  ext d
  simp only [Finset.mem_filter, mem_dartsOf_iff, mem_faceDarts_iff]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hf, h⟩⟩

/-- For any dart `d₀` on a triangular face `f = faceOf M d₀`, `faceDarts M f` is
`{d₀, M.facePerm d₀, (M.facePerm ^ 2) d₀}`. -/
theorem faceDarts_eq_triple [DecidableEq T.Dart] {M : PlanarMap T}
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (d₀ : T.Dart) :
    faceDarts M (faceOf M d₀) = {d₀, M.facePerm d₀, (M.facePerm ^ 2) d₀} := by
  classical
  ext d
  simp only [mem_faceDarts_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨k, hk⟩ := ((faceOf_eq_iff M).mp h).symm.exists_nat_pow_eq
    have hmod : ∀ q : ℕ, (M.facePerm ^ (3 * q)) d₀ = d₀ := by
      intro q; induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, pow_add, Perm.mul_apply, htri, ih]
    have hpow : (M.facePerm ^ (k % 3)) d₀ = d := by
      rw [← hk]
      conv_rhs => rw [← Nat.div_add_mod k 3]
      rw [Nat.add_comm, pow_add, Perm.mul_apply, hmod]
    have hlt : k % 3 < 3 := Nat.mod_lt k (by omega)
    rcases (by omega : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2) with hkm | hkm | hkm
    · left; simpa [hkm] using hpow.symm
    · right; left; simpa [hkm] using hpow.symm
    · right; right; simpa [hkm] using hpow.symm
  · rintro (rfl | rfl | rfl)
    · rfl
    · exact faceOf_facePerm M d₀
    · exact faceOf_facePerm_pow M d₀ 2

/-- **3-Color Signed Sperner Lemma**: in any triangulated planar map, if the boundary sum of
`spernerWeight3 c` over `bdyDarts M K` is nonzero, then `K` contains a rainbow face
`(d₀, M.facePerm d₀, (M.facePerm ^ 2) d₀)` whose three vertices receive all three colors
`0, 1, 2`. -/
theorem exists_rainbow_face_three_of_tri {M : PlanarMap T}
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (K : Finset (Face M))
    (c : V → Fin 3) (hne : ∑ d ∈ bdyDarts M K, spernerWeight3 c d ≠ 0) :
    ∃ d₀ : T.Dart, faceOf M d₀ ∈ K ∧
      ((c d₀.fst = 0 ∧ c (M.facePerm d₀).fst = 1 ∧ c ((M.facePerm ^ 2) d₀).fst = 2) ∨
       (c d₀.fst = 0 ∧ c (M.facePerm d₀).fst = 2 ∧ c ((M.facePerm ^ 2) d₀).fst = 1)) := by
  classical
  have hsum :=
    (sum_dartsOf_eq_sum_bdyDarts K (spernerWeight3 c) (spernerWeight3_symm c)).symm.trans
      (sum_dartsOf_eq_sum_faces K (spernerWeight3 c))
  rw [hsum] at hne
  obtain ⟨f, hfK, hfne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  induction f using Quotient.inductionOn with | _ d =>
  rw [show Quotient.mk (SameCycle.setoid M.facePerm) d = faceOf M d from rfl] at hfK hfne
  rw [faceDarts_eq_triple htri d] at hfne
  obtain ⟨h01, h12, h02⟩ := face_darts_pairwise_ne_of_tri htri d
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩),
    Finset.sum_pair h12] at hfne
  set d₁ := M.facePerm d
  set d₂ := (M.facePerm ^ 2) d
  have hs0 : d.snd = d₁.fst := (M.facePerm_fst d).symm
  have hs1 : d₁.snd = d₂.fst := by
    change (M.facePerm d).snd = ((M.facePerm ^ 2) d).fst
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have hs2 : d₂.snd = d.fst := by
    have h3 : (M.facePerm d₂).fst = d₂.snd := M.facePerm_fst d₂
    have hper : M.facePerm d₂ = d := by
      change (M.facePerm * M.facePerm ^ 2) d = d
      rw [← pow_succ', htri]
    rw [← h3, hper]
  have hcheck : ∀ (a b e : Fin 3),
      (if a = 0 ∧ b = 1 then (1 : ℤ) else if a = 1 ∧ b = 0 then -1 else 0) +
      ((if b = 0 ∧ e = 1 then (1 : ℤ) else if b = 1 ∧ e = 0 then -1 else 0) +
       (if e = 0 ∧ a = 1 then (1 : ℤ) else if e = 1 ∧ a = 0 then -1 else 0)) ≠ 0 →
      (a = 0 ∧ b = 1 ∧ e = 2) ∨ (a = 0 ∧ b = 2 ∧ e = 1) ∨
      (b = 0 ∧ e = 1 ∧ a = 2) ∨ (b = 0 ∧ e = 2 ∧ a = 1) ∨
      (e = 0 ∧ a = 1 ∧ b = 2) ∨ (e = 0 ∧ a = 2 ∧ b = 1) := by
    intro a b e; fin_cases a <;> fin_cases b <;> fin_cases e <;> decide
  have hval : (if c d.fst = 0 ∧ c d₁.fst = 1 then (1 : ℤ)
        else if c d.fst = 1 ∧ c d₁.fst = 0 then -1 else 0) +
      ((if c d₁.fst = 0 ∧ c d₂.fst = 1 then (1 : ℤ)
        else if c d₁.fst = 1 ∧ c d₂.fst = 0 then -1 else 0) +
       (if c d₂.fst = 0 ∧ c d.fst = 1 then (1 : ℤ)
        else if c d₂.fst = 1 ∧ c d.fst = 0 then -1 else 0)) ≠ 0 := by
    simpa [spernerWeight3, hs0, hs1, hs2] using hfne
  have hfp1 : M.facePerm d₁ = d₂ := by
    change (M.facePerm * M.facePerm) d = (M.facePerm ^ 2) d; rw [pow_two]
  have hfp2 : (M.facePerm ^ 2) d₁ = d := by
    change (M.facePerm ^ 2 * M.facePerm) d = d; rw [← pow_succ, htri]
  have hfp3 : M.facePerm d₂ = d := by
    change (M.facePerm * M.facePerm ^ 2) d = d; rw [← pow_succ', htri]
  have hfp4 : (M.facePerm ^ 2) d₂ = d₁ := by
    change (M.facePerm ^ 2 * M.facePerm ^ 2) d = M.facePerm d
    rw [← pow_add, show (2 : ℕ) + 2 = 1 + 3 by rfl, pow_add, Perm.mul_apply, htri, pow_one]
  rcases hcheck (c d.fst) (c d₁.fst) (c d₂.fst) hval with
    ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ |
    ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩
  · exact ⟨d, hfK, Or.inl ⟨h0, h1, h2'⟩⟩
  · exact ⟨d, hfK, Or.inr ⟨h0, h1, h2'⟩⟩
  · exact ⟨d₁, by rw [faceOf_facePerm]; exact hfK, Or.inl ⟨h0, hfp1.symm ▸ h1, hfp2.symm ▸ h2'⟩⟩
  · exact ⟨d₁, by rw [faceOf_facePerm]; exact hfK, Or.inr ⟨h0, hfp1.symm ▸ h1, hfp2.symm ▸ h2'⟩⟩
  · exact ⟨d₂, by rw [faceOf_facePerm_pow]; exact hfK,
      Or.inl ⟨h0, hfp3.symm ▸ h1, hfp4.symm ▸ h2'⟩⟩
  · exact ⟨d₂, by rw [faceOf_facePerm_pow]; exact hfK,
      Or.inr ⟨h0, hfp3.symm ▸ h1, hfp4.symm ▸ h2'⟩⟩

/-- **3-Color Signed Sperner Lemma**: if the boundary sum of `spernerWeight3 c` over `bdyDarts M K`
is nonzero, then `K` contains a rainbow face `(d₀, M.facePerm d₀, (M.facePerm ^ 2) d₀)` whose three
vertices receive all three colors `0, 1, 2`.
See `exists_rainbow_face_three_of_tri` for the strengthened form without `h2`. -/
theorem exists_rainbow_face_three {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (K : Finset (Face M))
    (c : V → Fin 3) (hne : ∑ d ∈ bdyDarts M K, spernerWeight3 c d ≠ 0) :
    ∃ d₀ : T.Dart, faceOf M d₀ ∈ K ∧
      ((c d₀.fst = 0 ∧ c (M.facePerm d₀).fst = 1 ∧ c ((M.facePerm ^ 2) d₀).fst = 2) ∨
       (c d₀.fst = 0 ∧ c (M.facePerm d₀).fst = 2 ∧ c ((M.facePerm ^ 2) d₀).fst = 1)) :=
  (fun _ ↦ exists_rainbow_face_three_of_tri htri K c hne) h2

/-- **5-Color Pentagram Signed Sperner Lemma**: in any triangulated planar map, if the boundary sum
of `spernerWeight5 c` over `bdyDarts M K` is nonzero, then `K` contains a face whose three vertices
receive a non-consecutive triple `{i, i + 1, i + 3}` in `Fin 5`. -/
theorem exists_nonconsec_rainbow_face_five_of_tri {M : PlanarMap T}
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (K : Finset (Face M))
    (c : V → Fin 5) (hne : ∑ d ∈ bdyDarts M K, spernerWeight5 c d ≠ 0) :
    ∃ (d₀ : T.Dart) (i : Fin 5), faceOf M d₀ ∈ K ∧
      ((c d₀.fst = i ∧ c (M.facePerm d₀).fst = i + 1 ∧ c ((M.facePerm ^ 2) d₀).fst = i + 3) ∨
       (c d₀.fst = i ∧ c (M.facePerm d₀).fst = i + 3 ∧ c ((M.facePerm ^ 2) d₀).fst = i + 1)) := by
  classical
  have hsum :=
    (sum_dartsOf_eq_sum_bdyDarts K (spernerWeight5 c) (spernerWeight5_symm c)).symm.trans
      (sum_dartsOf_eq_sum_faces K (spernerWeight5 c))
  rw [hsum] at hne
  obtain ⟨f, hfK, hfne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  induction f using Quotient.inductionOn with | _ d =>
  rw [show Quotient.mk (SameCycle.setoid M.facePerm) d = faceOf M d from rfl] at hfK hfne
  rw [faceDarts_eq_triple htri d] at hfne
  obtain ⟨h01, h12, h02⟩ := face_darts_pairwise_ne_of_tri htri d
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨h01, h02⟩),
    Finset.sum_pair h12] at hfne
  set d₁ := M.facePerm d
  set d₂ := (M.facePerm ^ 2) d
  have hs0 : d.snd = d₁.fst := (M.facePerm_fst d).symm
  have hs1 : d₁.snd = d₂.fst := by
    change (M.facePerm d).snd = ((M.facePerm ^ 2) d).fst
    rw [pow_two, Perm.mul_apply, M.facePerm_fst]
  have hs2 : d₂.snd = d.fst := by
    have h3 : (M.facePerm d₂).fst = d₂.snd := M.facePerm_fst d₂
    have hper : M.facePerm d₂ = d := by
      change (M.facePerm * M.facePerm ^ 2) d = d
      rw [← pow_succ', htri]
    rw [← h3, hper]
  have hval : delta5 (c d.fst) (c d₁.fst) +
      (delta5 (c d₁.fst) (c d₂.fst) + delta5 (c d₂.fst) (c d.fst)) ≠ 0 := by
    simpa [spernerWeight5, hs0, hs1, hs2] using hfne
  have hcheck : ∀ (a b e : Fin 5),
      delta5 a b + (delta5 b e + delta5 e a) ≠ 0 →
      ∃ i : Fin 5,
        (a = i ∧ b = i + 1 ∧ e = i + 3) ∨ (a = i ∧ b = i + 3 ∧ e = i + 1) ∨
        (b = i ∧ e = i + 1 ∧ a = i + 3) ∨ (b = i ∧ e = i + 3 ∧ a = i + 1) ∨
        (e = i ∧ a = i + 1 ∧ b = i + 3) ∨ (e = i ∧ a = i + 3 ∧ b = i + 1) := by
    intro a b e; fin_cases a <;> fin_cases b <;> fin_cases e <;> decide
  have hfp1 : M.facePerm d₁ = d₂ := by
    change (M.facePerm * M.facePerm) d = (M.facePerm ^ 2) d; rw [pow_two]
  have hfp2 : (M.facePerm ^ 2) d₁ = d := by
    change (M.facePerm ^ 2 * M.facePerm) d = d; rw [← pow_succ, htri]
  have hfp3 : M.facePerm d₂ = d := by
    change (M.facePerm * M.facePerm ^ 2) d = d; rw [← pow_succ', htri]
  have hfp4 : (M.facePerm ^ 2) d₂ = d₁ := by
    change (M.facePerm ^ 2 * M.facePerm ^ 2) d = M.facePerm d
    rw [← pow_add, show (2 : ℕ) + 2 = 1 + 3 by rfl, pow_add, Perm.mul_apply, htri, pow_one]
  obtain ⟨i, hi⟩ := hcheck (c d.fst) (c d₁.fst) (c d₂.fst) hval
  rcases hi with ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩ |
      ⟨h0, h1, h2'⟩ | ⟨h0, h1, h2'⟩
  · exact ⟨d, i, hfK, Or.inl ⟨h0, h1, h2'⟩⟩
  · exact ⟨d, i, hfK, Or.inr ⟨h0, h1, h2'⟩⟩
  · exact ⟨d₁, i, by rw [faceOf_facePerm]; exact hfK, Or.inl ⟨h0, hfp1.symm ▸ h1, hfp2.symm ▸ h2'⟩⟩
  · exact ⟨d₁, i, by rw [faceOf_facePerm]; exact hfK, Or.inr ⟨h0, hfp1.symm ▸ h1, hfp2.symm ▸ h2'⟩⟩
  · exact ⟨d₂, i, by rw [faceOf_facePerm_pow]; exact hfK,
      Or.inl ⟨h0, hfp3.symm ▸ h1, hfp4.symm ▸ h2'⟩⟩
  · exact ⟨d₂, i, by rw [faceOf_facePerm_pow]; exact hfK,
      Or.inr ⟨h0, hfp3.symm ▸ h1, hfp4.symm ▸ h2'⟩⟩

/-- **5-Color Pentagram Signed Sperner Lemma**: if the boundary sum of `spernerWeight5 c` over
`bdyDarts M K` is nonzero, then `K` contains a face whose three vertices receive a non-consecutive
triple `{i, i + 1, i + 3}` in `Fin 5`.
See `exists_nonconsec_rainbow_face_five_of_tri` for the strengthened form without `h2`. -/
theorem exists_nonconsec_rainbow_face_five {M : PlanarMap T} (h2 : T.IsVertexConnected 2)
    (htri : ∀ d : T.Dart, (M.facePerm ^ 3) d = d) (K : Finset (Face M))
    (c : V → Fin 5) (hne : ∑ d ∈ bdyDarts M K, spernerWeight5 c d ≠ 0) :
    ∃ (d₀ : T.Dart) (i : Fin 5), faceOf M d₀ ∈ K ∧
      ((c d₀.fst = i ∧ c (M.facePerm d₀).fst = i + 1 ∧ c ((M.facePerm ^ 2) d₀).fst = i + 3) ∨
       (c d₀.fst = i ∧ c (M.facePerm d₀).fst = i + 3 ∧ c ((M.facePerm ^ 2) d₀).fst = i + 1)) :=
  (fun _ ↦ exists_nonconsec_rainbow_face_five_of_tri htri K c hne) h2

end SignedSperner

end PaperLib.ProductStructure
