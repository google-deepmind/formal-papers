module

public import PaperLib.SetTheory.Descriptive.EllentuckTopology
public import PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Basic

/-!
# The Abstract Ellentuck Theorem, Finite Borel Colorings, and the Canonical Ellentuck Space

This module builds the infinite-dimensional Ramsey theory of Todorčević's topological Ramsey spaces
on top of `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Basic`:

1. **Combinatorial Ramsey predicates**:
   acceptance (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Accepts`), rejection
   (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Rejects`), decision
   (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Decides`), completely Ramsey sets
   (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsCompletelyRamsey`), and Ramsey-null sets
   (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsRamseyNull`), together with Axiom A.3(2)
   downward transfer, `approxSet`-monotonicity, and `(matSet a B).Nonempty` characterizations.
2. **Todorčević's Abstract Ellentuck Theorem**:
   stage-by-stage fusion diagonalization, decision fusion
   (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.exists_approxSet_forall_decides`), Axiom A.4
   rejection-propagation fusion
   (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Rejects.exists_approxSet_forall_rejects`),
   complete Ramseyness of `ellentuckTopology R`-open sets, $\sigma$-ideal closure of
   `IsRamseyNull`, nowhere-dense and meager collapse
   (`TopologicalRamseySpace.isRamseyNull_iff_isNowhereDense_ellentuckTopology`,
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isRamseyNull_iff_isMeagre_ellentuckTopology`),
   Baireness of `ellentuckTopology R`
   (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.baireSpace_ellentuckTopology`),
   $\sigma$-algebra closure of `IsCompletelyRamsey`, the exact Ellentuck equivalence
   `TopologicalRamseySpace.isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology`, and
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsCompletelyRamsey.of_measurableSet` for
   metric-Borel sets.
3. **Finite Borel coloring Ramsey property**:
   `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.exists_approxSet_monochromatic_of_depth_eq`
   and `TopologicalRamseySpace.exists_approxSet_depth_monochromatic_of_le_approx` producing a
   monochromatic `[s, B]` with `B ∈ approxSet (depth A s) A` (and `B ∈ approxSet n A` when
   `depth A s = n`).
4. **Canonical Ellentuck space and depth-sharpness counterexample**:
   the `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace Descriptive.InfSubNat (Finset ℕ)` instance
   (`PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instTopologicalRamseySpaceInfSubNat`), bridge
   identities with `Descriptive.infSubCube` and `Descriptive.ellentuckSet`, and the explicit
   counterexample
   `TopologicalRamseySpace.not_forall_le_approx_exists_approxSet_monochromatic_infSubNat` showing
   why `B ∈ approxSet n A` fails when `depth A s < n`.

## Main definitions

- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Accepts`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Rejects`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Decides`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsCompletelyRamsey`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsRamseyNull`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.instTopologicalRamseySpaceInfSubNat`

## Main results

- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isCompletelyRamsey_iff_matSet_nonempty`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.exists_approxSet_forall_decides`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.Rejects.exists_approxSet_forall_rejects`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isCompletelyRamsey_of_isOpen_ellentuckTopology`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isCompletelyRamsey_of_isOpen`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsRamseyNull.iUnion`,
  `TopologicalRamseySpace.isRamseyNull_iff_isNowhereDense_ellentuckTopology`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.isRamseyNull_iff_isMeagre_ellentuckTopology`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.baireSpace_ellentuckTopology`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsCompletelyRamsey.compl`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsCompletelyRamsey.iUnion`,
  `TopologicalRamseySpace.isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.IsCompletelyRamsey.of_measurableSet`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.exists_approxSet_monochromatic_of_depth_eq`,
  `TopologicalRamseySpace.exists_approxSet_color_monochromatic_of_depth_eq`,
  `TopologicalRamseySpace.exists_approxSet_depth_monochromatic_of_le_approx`
- `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.approx_infSubNat`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.cone_infSubNat_eq_infSubCube`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.matSet_infSubNat_eq`,
  `PaperLib.SetTheory.Ramsey.TopologicalRamseySpace.matSet_infSubNat_appendFinset`,
  `TopologicalRamseySpace.not_forall_le_approx_exists_approxSet_monochromatic_infSubNat`

## References

- Stevo Todorčević, *Introduction to Ramsey Spaces*, Annals of Mathematics Studies 174,
  Princeton University Press, 2010 (`doi:10.1515/9781400835409`).
- Alexander S. Kechris, *Classical Descriptive Set Theory*, Graduate Texts in Mathematics 156,
  Springer, 1995 (`doi:10.1007/978-1-4612-4190-4`, ISBN `0-387-94374-9`).
- Fred Galvin and Karel Prikry, *Borel sets and Ramsey's theorem*, Journal of Symbolic Logic 38
  (1973), 193–198 (`doi:10.2307/2272055`).
- Erik Ellentuck, *A new proof that analytic sets are Ramsey*, Journal of Symbolic Logic 39
  (1974), 163–165 (`doi:10.2307/2272356`).
- Adrian R. D. Mathias, *Happy families*, Annals of Mathematical Logic 12 (1977), 59–111
  (`doi:10.1016/0003-4843(77)90006-7`).
* Balázs Bursics, Zoltán Vidnyánszky, *Hyperfiniteness on Topological Ramsey Spaces*,
  arXiv:2412.01315 (2024) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PaperLib.SetTheory.Ramsey.TopologicalRamseySpace

section CombinatorialRamseyPredicates

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- Symmetric depth stability: if `depth A a ≤ k` and `A ∈ approxSet k B`, then
`depth B a = depth A a`. -/
theorem depth_eq_of_mem_approxSet_left {A B : R} {a : AR} {k : ℕ}
    (hdepth : depth A a ≤ (k : ℕ∞)) (hA : A ∈ approxSet k B) : depth B a = depth A a := by
  have hlt : depth A a < ⊤ := lt_of_le_of_lt hdepth (ENat.natCast_lt_top k)
  rcases WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hlt) with ⟨d, hd⟩
  have hd_eq : depth A a = (d : ℕ∞) := hd.symm
  have hdk : d ≤ k := Nat.cast_le.mp (hd_eq ▸ hdepth)
  obtain ⟨h1, h2⟩ := depth_eq_coe_iff.mp hd_eq
  rw [hd_eq, depth_eq_coe_iff]
  refine ⟨(approx_eq_of_mem_approxSet_of_le hA hdk) ▸ h1, fun j hj ↦ ?_⟩
  rw [← approx_eq_of_mem_approxSet_of_le hA (hj.le.trans hdk)]
  exact h2 j hj

/-- `B : R` **accepts** `a : AR` for `X : Set R` if `matSet a B ⊆ X`. -/
def Accepts (X : Set R) (a : AR) (B : R) : Prop := matSet a B ⊆ X

lemma accepts_def (X : Set R) (a : AR) (B : R) : Accepts X a B = (matSet a B ⊆ X) := by rfl

@[simp, grind =]
lemma accepts_iff {X : Set R} {a : AR} {B : R} : Accepts X a B ↔ matSet a B ⊆ X := Iff.rfl

lemma Accepts.mono_right {X : Set R} {a : AR} {A B : R}
    (h : Accepts X a B) (hAB : A ≤ B) : Accepts X a A :=
  (matSet_mono_right a hAB).trans h

lemma Accepts.mono_approxSet {X : Set R} {a : AR} {A B : R} {m : ℕ}
    (h : Accepts X a B) (hAB : A ∈ approxSet m B) : Accepts X a A :=
  h.mono_right (mem_approxSet_iff.mp hAB).1

lemma accepts_univ (a : AR) (B : R) : Accepts Set.univ a B := Set.subset_univ _

lemma not_accepts_empty_of_depth_lt_top {a : AR} {B : R} (h : depth B a < ⊤) :
    ¬ Accepts ∅ a B := fun hAcc ↦
  let ⟨_, hC⟩ := depth_lt_top_iff_matSet_nonempty.mp h
  hAcc hC

/-- `B : R` **rejects** `a : AR` for `X : Set R` if whenever `depth B a = (k : ℕ∞)`, no
`A ∈ approxSet k B` accepts `a` for `X`. -/
def Rejects (X : Set R) (a : AR) (B : R) : Prop :=
  ∀ k : ℕ, depth B a = (k : ℕ∞) → ∀ A ∈ approxSet k B, ¬ Accepts X a A

lemma rejects_def (X : Set R) (a : AR) (B : R) :
    Rejects X a B =
      (∀ k : ℕ, depth B a = (k : ℕ∞) → ∀ A ∈ approxSet k B, ¬ Accepts X a A) := by rfl

@[grind =]
lemma rejects_iff {X : Set R} {a : AR} {B : R} :
    Rejects X a B ↔ ∀ k : ℕ, depth B a = (k : ℕ∞) → ∀ A ∈ approxSet k B, ¬ Accepts X a A :=
  Iff.rfl

/-- By Axiom A.3(2), when `depth B a = (k : ℕ∞)`, `Rejects X a B` holds iff no `A ≤ B` with
`(matSet a A).Nonempty` accepts `a` for `X`. -/
theorem rejects_iff_forall_le_not_accepts {X : Set R} {a : AR} {B : R} {k : ℕ}
    (hk : depth B a = (k : ℕ∞)) :
    Rejects X a B ↔ ∀ A : R, A ≤ B → (matSet a A).Nonempty → ¬ Accepts X a A := by
  constructor
  · intro hRej A hAB hne hAcc
    obtain ⟨A', hA'B, _, hsub⟩ := exists_mem_approxSet_matSet_subset hAB hne hk
    exact hRej k hk A' hA'B (hsub.trans hAcc)
  · intro hfor k' hk' A hAB
    obtain rfl : k = k' := Nat.cast_inj.mp (hk.symm.trans hk')
    exact hfor A (mem_approxSet_iff.mp hAB).1
      (matSet_nonempty_of_depth_le (le_of_eq hk) hAB)

lemma Rejects.not_accepts {X : Set R} {a : AR} {B : R} {k : ℕ}
    (hk : depth B a = (k : ℕ∞)) (h : Rejects X a B) : ¬ Accepts X a B :=
  h k hk B (self_mem_approxSet k B)

lemma Rejects.not_accepts_of_mem_approxSet {X : Set R} {a : AR} {A B : R} {m : ℕ}
    (h : Rejects X a B) (hdepth : depth B a ≤ (m : ℕ∞)) (hAB : A ∈ approxSet m B) :
    ¬ Accepts X a A := by
  have hlt : depth B a < ⊤ := lt_of_le_of_lt hdepth (ENat.natCast_lt_top m)
  rcases WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hlt) with ⟨k, hk⟩
  have hk_eq : depth B a = (k : ℕ∞) := hk.symm
  have hkm : k ≤ m := Nat.cast_le.mp (hk_eq ▸ hdepth)
  exact h k hk_eq A (approxSet_anti_left hkm B hAB)

lemma Rejects.mono_right {X : Set R} {a : AR} {A B : R}
    (h : Rejects X a B) (hAB : A ≤ B) : Rejects X a A := by
  intro m hm C hCA hAcc
  have hneC : (matSet a C).Nonempty := matSet_nonempty_of_depth_le (le_of_eq hm) hCA
  have hneB : (matSet a B).Nonempty :=
    hneC.mono (matSet_mono_right a (le_trans (mem_approxSet_iff.mp hCA).1 hAB))
  rcases WithTop.ne_top_iff_exists.mp
      (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr hneB)) with ⟨k, hk⟩
  exact (rejects_iff_forall_le_not_accepts hk.symm).mp h C
    (le_trans (mem_approxSet_iff.mp hCA).1 hAB) hneC hAcc

lemma Rejects.mono_approxSet {X : Set R} {a : AR} {A B : R} {m : ℕ}
    (h : Rejects X a B) (hAB : A ∈ approxSet m B) : Rejects X a A :=
  h.mono_right (mem_approxSet_iff.mp hAB).1

lemma not_rejects_univ_of_depth_lt_top {a : AR} {B : R} (h : depth B a < ⊤) :
    ¬ Rejects Set.univ a B := by
  rcases WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp h) with ⟨k, hk⟩
  exact fun hRej ↦ hRej.not_accepts hk.symm (accepts_univ a B)

/-- `B : R` **decides** `a : AR` for `X : Set R` if `B` accepts or rejects `a` for `X`. -/
def Decides (X : Set R) (a : AR) (B : R) : Prop := Accepts X a B ∨ Rejects X a B

lemma decides_def (X : Set R) (a : AR) (B : R) :
    Decides X a B = (Accepts X a B ∨ Rejects X a B) := by rfl

@[simp, grind =]
lemma decides_iff {X : Set R} {a : AR} {B : R} :
    Decides X a B ↔ Accepts X a B ∨ Rejects X a B := Iff.rfl

lemma Decides.mono_right {X : Set R} {a : AR} {A B : R}
    (h : Decides X a B) (hAB : A ≤ B) : Decides X a A :=
  h.elim (fun hA ↦ Or.inl (hA.mono_right hAB)) (fun hR ↦ Or.inr (hR.mono_right hAB))

lemma Decides.mono_approxSet {X : Set R} {a : AR} {A B : R} {m : ℕ}
    (h : Decides X a B) (hAB : A ∈ approxSet m B) : Decides X a A :=
  h.mono_right (mem_approxSet_iff.mp hAB).1

/-- For any `a : AR`, `B : R`, and `depth B a = (k : ℕ∞)`, some `A ∈ approxSet k B` decides `a`
for `X`. -/
theorem exists_mem_approxSet_decides (X : Set R) {a : AR} {B : R} {k : ℕ}
    (hk : depth B a = (k : ℕ∞)) : ∃ A ∈ approxSet k B, Decides X a A := by
  by_cases h : ∃ A ∈ approxSet k B, Accepts X a A
  · obtain ⟨A, hAB, hAcc⟩ := h
    exact ⟨A, hAB, Or.inl hAcc⟩
  · push Not at h
    refine ⟨B, self_mem_approxSet k B, Or.inr fun k' hk' A hAB ↦ ?_⟩
    obtain rfl : k = k' := Nat.cast_inj.mp (hk.symm.trans hk')
    exact h A hAB

/-- `X : Set R` is **completely Ramsey** if every `a : AR` and `B : R` with `depth B a = (k : ℕ∞)`
admit `A ∈ approxSet k B` such that `matSet a A ⊆ X` or `Disjoint (matSet a A) X`. -/
def IsCompletelyRamsey (X : Set R) : Prop :=
  ∀ (a : AR) (B : R) (k : ℕ), depth B a = (k : ℕ∞) →
    ∃ A ∈ approxSet k B, matSet a A ⊆ X ∨ Disjoint (matSet a A) X

lemma isCompletelyRamsey_def (X : Set R) :
    IsCompletelyRamsey X =
      (∀ (a : AR) (B : R) (k : ℕ), depth B a = (k : ℕ∞) →
        ∃ A ∈ approxSet k B, matSet a A ⊆ X ∨ Disjoint (matSet a A) X) := by rfl

@[grind =]
lemma isCompletelyRamsey_iff {X : Set R} :
    IsCompletelyRamsey X ↔
      ∀ (a : AR) (B : R) (k : ℕ), depth B a = (k : ℕ∞) →
        ∃ A ∈ approxSet k B, matSet a A ⊆ X ∨ Disjoint (matSet a A) X := Iff.rfl

/-- Equivalent characterization of `IsCompletelyRamsey X` quantifying over `(matSet a B).Nonempty`
via Axiom A.3(2). -/
theorem isCompletelyRamsey_iff_matSet_nonempty {X : Set R} :
    IsCompletelyRamsey X ↔
      ∀ (a : AR) (B : R), (matSet a B).Nonempty →
        ∃ A : R, A ≤ B ∧ (matSet a A).Nonempty ∧ (matSet a A ⊆ X ∨ Disjoint (matSet a A) X) := by
  constructor
  · intro hCR a B hne
    rcases WithTop.ne_top_iff_exists.mp
        (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr hne)) with ⟨k, hk⟩
    obtain ⟨A, hAB, hdisj⟩ := hCR a B k hk.symm
    exact ⟨A, (mem_approxSet_iff.mp hAB).1,
      matSet_nonempty_of_depth_le (le_of_eq hk.symm) hAB, hdisj⟩
  · intro hCR a B k hk
    have hne : (matSet a B).Nonempty :=
      depth_lt_top_iff_matSet_nonempty.mp (hk ▸ ENat.natCast_lt_top k)
    obtain ⟨A, hAB, hAne, hdisj⟩ := hCR a B hne
    obtain ⟨A', hA'B, _, hsub⟩ := exists_mem_approxSet_matSet_subset hAB hAne hk
    exact ⟨A', hA'B, hdisj.imp (fun h ↦ hsub.trans h) (fun h ↦ h.mono_left hsub)⟩

lemma isCompletelyRamsey_empty : IsCompletelyRamsey (∅ : Set R) :=
  fun _ B k _ ↦ ⟨B, self_mem_approxSet k B, Or.inr disjoint_bot_right⟩

lemma isCompletelyRamsey_univ : IsCompletelyRamsey (Set.univ : Set R) :=
  fun _ B k _ ↦ ⟨B, self_mem_approxSet k B, Or.inl (Set.subset_univ _)⟩

/-- `IsCompletelyRamsey` is closed under complementation. -/
theorem IsCompletelyRamsey.compl {X : Set R} (hX : IsCompletelyRamsey X) :
    IsCompletelyRamsey Xᶜ := by
  intro a B k hk
  obtain ⟨A, hAB, hA⟩ := hX a B k hk
  refine ⟨A, hAB, ?_⟩
  rcases hA with hsub | hdisj
  · exact Or.inr (Set.disjoint_compl_right_iff_subset.mpr hsub)
  · exact Or.inl (Set.subset_compl_iff_disjoint_right.mpr hdisj)

@[grind =]
lemma isCompletelyRamsey_compl_iff {X : Set R} :
    IsCompletelyRamsey Xᶜ ↔ IsCompletelyRamsey X :=
  ⟨fun h ↦ compl_compl X ▸ h.compl, IsCompletelyRamsey.compl⟩

/-- `X : Set R` is **Ramsey-null** if every `a : AR` and `B : R` with `depth B a = (k : ℕ∞)` admit
`A ∈ approxSet k B` such that `Disjoint (matSet a A) X`. -/
def IsRamseyNull (X : Set R) : Prop :=
  ∀ (a : AR) (B : R) (k : ℕ), depth B a = (k : ℕ∞) →
    ∃ A ∈ approxSet k B, Disjoint (matSet a A) X

lemma isRamseyNull_def (X : Set R) :
    IsRamseyNull X =
      (∀ (a : AR) (B : R) (k : ℕ), depth B a = (k : ℕ∞) →
        ∃ A ∈ approxSet k B, Disjoint (matSet a A) X) := by rfl

@[grind =]
lemma isRamseyNull_iff {X : Set R} :
    IsRamseyNull X ↔
      ∀ (a : AR) (B : R) (k : ℕ), depth B a = (k : ℕ∞) →
        ∃ A ∈ approxSet k B, Disjoint (matSet a A) X := Iff.rfl

theorem isRamseyNull_iff_matSet_nonempty {X : Set R} :
    IsRamseyNull X ↔
      ∀ (a : AR) (B : R), (matSet a B).Nonempty →
        ∃ A : R, A ≤ B ∧ (matSet a A).Nonempty ∧ Disjoint (matSet a A) X := by
  constructor
  · intro hN a B hne
    rcases WithTop.ne_top_iff_exists.mp
        (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr hne)) with ⟨k, hk⟩
    obtain ⟨A, hAB, hdisj⟩ := hN a B k hk.symm
    exact ⟨A, (mem_approxSet_iff.mp hAB).1,
      matSet_nonempty_of_depth_le (le_of_eq hk.symm) hAB, hdisj⟩
  · intro hN a B k hk
    have hne : (matSet a B).Nonempty :=
      depth_lt_top_iff_matSet_nonempty.mp (hk ▸ ENat.natCast_lt_top k)
    obtain ⟨A, hAB, hAne, hdisj⟩ := hN a B hne
    obtain ⟨A', hA'B, _, hsub⟩ := exists_mem_approxSet_matSet_subset hAB hAne hk
    exact ⟨A', hA'B, hdisj.mono_left hsub⟩

lemma isRamseyNull_empty : IsRamseyNull (∅ : Set R) :=
  fun _ B k _ ↦ ⟨B, self_mem_approxSet k B, disjoint_bot_right⟩

lemma not_isRamseyNull_univ : ¬ IsRamseyNull (Set.univ : Set R) := by
  intro h
  obtain ⟨A⟩ := instNonempty R
  have h0 : depth A (approx 0 A) = ((0 : ℕ) : ℕ∞) := by
    rw [depth_eq_coe_iff]
    exact ⟨le_rfl, fun j hj ↦ False.elim (Nat.not_lt_zero j hj)⟩
  obtain ⟨B, hBA, hdisj⟩ := h (approx 0 A) A 0 h0
  obtain ⟨C, hC⟩ := matSet_nonempty_of_depth_le (le_of_eq h0) hBA
  exact Set.disjoint_left.mp hdisj hC (Set.mem_univ C)

lemma IsRamseyNull.mono {X Y : Set R} (hY : IsRamseyNull Y) (hXY : X ⊆ Y) : IsRamseyNull X :=
  fun a B k hk ↦
    let ⟨A, hAB, hdisj⟩ := hY a B k hk
    ⟨A, hAB, hdisj.mono_right hXY⟩

/-- Every Ramsey-null subset of `R` is completely Ramsey. -/
theorem IsRamseyNull.isCompletelyRamsey {X : Set R} (hX : IsRamseyNull X) :
    IsCompletelyRamsey X := fun a B k hk ↦
  let ⟨A, hAB, hdisj⟩ := hX a B k hk
  ⟨A, hAB, Or.inr hdisj⟩

end CombinatorialRamseyPredicates

section AbstractEllentuckTheorem

open TopologicalSpace

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

private lemma exists_mem_approxSet_forall_list
    (Q : ℕ → AR → R → Prop)
    (hQ_mono : ∀ (k : ℕ) (b : AR) {A A' : R}, A' ≤ A → Q k b A → Q k b A')
    (B₀ : R) (k : ℕ)
    (hstep : ∀ (B : R) (b : AR), B ≤ B₀ → depth B b = (k : ℕ∞) →
      ∃ B' ∈ approxSet k B, Q k b B')
    (L : List AR) (B : R) (hBB₀ : B ≤ B₀) (hL : ∀ b ∈ L, depth B b = (k : ℕ∞)) :
    ∃ B' ∈ approxSet k B, ∀ b ∈ L, Q k b B' := by
  induction L generalizing B with
  | nil => exact ⟨B, self_mem_approxSet k B, fun _ hb ↦ False.elim (List.not_mem_nil hb)⟩
  | cons b L ih =>
    have hb : depth B b = (k : ℕ∞) := hL b List.mem_cons_self
    obtain ⟨B₁, hB₁B, hQb⟩ := hstep B b hBB₀ hb
    have hB₁_le : B₁ ≤ B₀ := le_trans (mem_approxSet_iff.mp hB₁B).1 hBB₀
    have hL₁ : ∀ c ∈ L, depth B₁ c = (k : ℕ∞) := fun c hc ↦ by
      have hc_eq := hL c (List.mem_cons_of_mem b hc)
      exact (depth_eq_of_mem_approxSet (le_of_eq hc_eq) hB₁B).trans hc_eq
    obtain ⟨B₂, hB₂B₁, hQL⟩ := ih B₁ hB₁_le hL₁
    refine ⟨B₂, mem_approxSet_trans hB₂B₁ hB₁B, fun c hc ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hcL
    · exact hQ_mono k c (mem_approxSet_iff.mp hB₂B₁).1 hQb
    · exact hQL c hcL

private lemma exists_fusionSeq_of_depth_step
    (Q : ℕ → AR → R → Prop)
    (hQ_mono : ∀ (k : ℕ) (b : AR) {A A' : R}, A' ≤ A → Q k b A → Q k b A')
    (B₀ : R) (k₀ : ℕ)
    (hstep : ∀ (k : ℕ) (B : R) (b : AR), k₀ ≤ k → B ≤ B₀ → depth B b = (k : ℕ∞) →
      ∃ B' ∈ approxSet k B, Q k b B') :
    ∃ (A : ℕ → R) (hA : IsFusionSeq A),
      (∀ k ≤ k₀, A k = B₀) ∧
      fusionLim hA ∈ approxSet k₀ B₀ ∧
      ∀ (k : ℕ) (b : AR), k₀ ≤ k → depth (A k) b = (k : ℕ∞) → Q k b (A (k + 1)) := by
  classical
  have hnext_ex : ∀ (k : ℕ) (p : {B : R // B ≤ B₀}), k₀ ≤ k →
      ∃ B' : {B' : R // B' ≤ B₀}, B'.val ∈ approxSet k p.val ∧
        ∀ b : AR, depth p.val b = (k : ℕ∞) → Q k b B'.val := by
    intro k ⟨B, hBB₀⟩ hk
    have hfin : {b : AR | depth B b = (k : ℕ∞)}.Finite :=
      (finite_le_fin (R := R) (approx k B)).subset fun _ hb ↦ (depth_eq_coe_iff.mp hb).1
    let L : List AR := hfin.toFinset.toList
    have hL : ∀ b ∈ L, depth B b = (k : ℕ∞) := fun b hb ↦
      hfin.mem_toFinset.mp (Finset.mem_toList.mp hb)
    obtain ⟨B', hB'B, hQ⟩ := exists_mem_approxSet_forall_list Q hQ_mono B₀ k
      (fun C b hC hb ↦ hstep k C b hk hC hb) L B hBB₀ hL
    refine ⟨⟨B', le_trans (mem_approxSet_iff.mp hB'B).1 hBB₀⟩, hB'B, fun b hb ↦ hQ b ?_⟩
    exact Finset.mem_toList.mpr (hfin.mem_toFinset.mpr hb)
  choose nextB hnextB_mem hnextB_Q using hnext_ex
  let state : ℕ → {B : R // B ≤ B₀} :=
    Nat.rec ⟨B₀, le_rfl⟩ fun k p ↦ if hk : k₀ ≤ k then nextB k p hk else ⟨B₀, le_rfl⟩
  let A : ℕ → R := fun k ↦ (state k).val
  have hA_le_k₀ : ∀ k ≤ k₀, A k = B₀ := by
    intro k hk
    cases k with
    | zero => rfl
    | succ k =>
      have hnot : ¬ k₀ ≤ k := Nat.not_le_of_gt hk
      simp [A, state, hnot]
  have hA_fus : IsFusionSeq A := by
    rw [isFusionSeq_iff]
    intro k
    by_cases hk : k₀ ≤ k
    · simpa [A, state, hk] using hnextB_mem k (state k) hk
    · have hk1 : k + 1 ≤ k₀ := Nat.lt_of_not_ge hk
      rw [hA_le_k₀ (k + 1) hk1, hA_le_k₀ k (Nat.le_of_lt hk1)]
      exact self_mem_approxSet k B₀
  have hlim : fusionLim hA_fus ∈ approxSet k₀ B₀ := by
    rw [← hA_le_k₀ k₀ le_rfl]
    exact fusionLim_mem_approxSet hA_fus k₀
  refine ⟨A, hA_fus, hA_le_k₀, hlim, fun k b hk hb ↦ ?_⟩
  simpa [A, state, hk] using hnextB_Q k (state k) hk b hb

/-- **Decision fusion lemma**: given `depth B₀ a₀ = (k₀ : ℕ∞)`, there exists `A ∈ approxSet k₀ B₀`
that decides every `b : AR` with `IsInitSegAR R a₀ b` and `(matSet b A).Nonempty` for `X`. -/
theorem exists_approxSet_forall_decides (X : Set R) {a₀ : AR} {B₀ : R} {k₀ : ℕ}
    (hk₀ : depth B₀ a₀ = (k₀ : ℕ∞)) :
    ∃ A ∈ approxSet k₀ B₀,
      ∀ b : AR, IsInitSegAR R a₀ b → (matSet b A).Nonempty → Decides X b A := by
  let Q : ℕ → AR → R → Prop := fun _ b A ↦ IsInitSegAR R a₀ b → Decides X b A
  have hQ_mono : ∀ (k : ℕ) (b : AR) {A A' : R}, A' ≤ A → Q k b A → Q k b A' :=
    fun _ _ _ _ hle hQ hab ↦ (hQ hab).mono_right hle
  obtain ⟨A, hA, _, hlim, hstep⟩ := exists_fusionSeq_of_depth_step Q hQ_mono B₀ k₀
    fun k B b _ _ hb ↦ by
      by_cases hab : IsInitSegAR R a₀ b
      · obtain ⟨B', hB'B, hDec⟩ := exists_mem_approxSet_decides X hb
        exact ⟨B', hB'B, fun _ ↦ hDec⟩
      · exact ⟨B, self_mem_approxSet k B, fun h ↦ False.elim (hab h)⟩
  refine ⟨fusionLim hA, hlim, fun b hab hne ↦ ?_⟩
  rcases WithTop.ne_top_iff_exists.mp
      (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr hne)) with ⟨k, hk⟩
  have hk_eq : depth (fusionLim hA) b = (k : ℕ∞) := hk.symm
  have hk₀_lim : depth (fusionLim hA) a₀ = (k₀ : ℕ∞) :=
    (depth_eq_of_mem_approxSet (le_of_eq hk₀) hlim).trans hk₀
  have hle_k₀ : k₀ ≤ k := by
    rw [← Nat.cast_le (α := ℕ∞), ← hk₀_lim, ← hk_eq]
    exact depth_mono_initSeg hab
  have hAk : depth (A k) b = (k : ℕ∞) :=
    (depth_eq_of_mem_approxSet_left (le_of_eq hk_eq) (fusionLim_mem_approxSet hA k)).trans hk_eq
  exact (hstep k b hle_k₀ hAk hab).mono_right (fusionLim_le hA (k + 1))

/-- **Rejection-propagation fusion via Axiom A.4**: if `A₀` decides every `b` above `a₀` and
rejects `a₀` for `X`, then some `D ∈ approxSet k₀ A₀` forces `Rejects X (approx m C) A₀` for all
`C ∈ matSet a₀ D` and `m ≥ lengthAR R a₀` (hence `Rejects X b A₀` and `¬ Accepts X b A₀` for every
`b` above `a₀` with `(matSet b D).Nonempty`). -/
theorem Rejects.exists_approxSet_forall_rejects {X : Set R} {a₀ : AR} {A₀ : R} {k₀ : ℕ}
    (hk₀ : depth A₀ a₀ = (k₀ : ℕ∞))
    (hDec : ∀ b : AR, IsInitSegAR R a₀ b → (matSet b A₀).Nonempty → Decides X b A₀)
    (hRej : Rejects X a₀ A₀) :
    ∃ D ∈ approxSet k₀ A₀,
      (∀ C ∈ matSet a₀ D, ∀ m : ℕ, lengthAR R a₀ ≤ m → Rejects X (approx m C) A₀) ∧
      ∀ b : AR, IsInitSegAR R a₀ b → (matSet b D).Nonempty →
        Rejects X b A₀ ∧ ¬ Accepts X b A₀ := by
  let O : Set AR := {c : AR | IsInitSegAR R a₀ c ∧ (matSet c A₀).Nonempty ∧ Rejects X c A₀}
  let Q : ℕ → AR → R → Prop := fun _ b D ↦
    (IsInitSegAR R a₀ b ∧ Rejects X b A₀) →
      ∀ C ∈ matSet b D, Rejects X (approx (lengthAR R b + 1) C) A₀
  have hQ_mono : ∀ (k : ℕ) (b : AR) {A A' : R}, A' ≤ A → Q k b A → Q k b A' :=
    fun _ _ _ _ hle hQ hcond C hC ↦ hQ hcond C (matSet_mono_right _ hle hC)
  obtain ⟨D_seq, hD, _, hlim, hstep⟩ := exists_fusionSeq_of_depth_step Q hQ_mono A₀ k₀
    fun k B b _ hBA₀ hb ↦ by
      by_cases hcond : IsInitSegAR R a₀ b ∧ Rejects X b A₀
      · obtain ⟨B', hB'B, hP⟩ := exists_mem_approxSet_pigeonhole_approx_succ O hb
        rcases hP with hIn | hOut
        · exact ⟨B', hB'B, fun _ C hC ↦ (hIn C hC).2.2⟩
        · exfalso
          have hAcc : Accepts X b B' := by
            intro C hC
            let c : AR := approx (lengthAR R b + 1) C
            have hCB' : C ≤ B' := (mem_matSet_iff.mp hC).1
            have hCA₀ : C ≤ A₀ := le_trans hCB' (le_trans (mem_approxSet_iff.mp hB'B).1 hBA₀)
            have hCc : C ∈ matSet c A₀ := mem_matSet_iff.mpr ⟨hCA₀, _, rfl⟩
            have hbc : IsInitSegAR R b c := by
              have hb_len := (mem_matSet_iff_le_and_approx_lengthAR.mp hC).2
              rw [← hb_len]
              exact isInitSegAR_approx (Nat.le_succ _) C
            have hac : IsInitSegAR R a₀ c := hcond.1.trans hbc
            have hc_notO : c ∉ O := hOut C hC
            have hc_notRej : ¬ Rejects X c A₀ := fun hr ↦ hc_notO ⟨hac, ⟨C, hCc⟩, hr⟩
            have hc_Acc : Accepts X c A₀ := (hDec c hac ⟨C, hCc⟩).resolve_right hc_notRej
            exact hc_Acc hCc
          have hRejB' : Rejects X b B' :=
            hcond.2.mono_right (le_trans (mem_approxSet_iff.mp hB'B).1 hBA₀)
          have hdepthB' : depth B' b = (k : ℕ∞) :=
            (depth_eq_of_mem_approxSet (le_of_eq hb) hB'B).trans hb
          exact hRejB'.not_accepts hdepthB' hAcc
      · exact ⟨B, self_mem_approxSet k B, fun h ↦ False.elim (hcond h)⟩
  let D : R := fusionLim hD
  have hdepthD_a₀ : depth D a₀ = (k₀ : ℕ∞) :=
    (depth_eq_of_mem_approxSet (le_of_eq hk₀) hlim).trans hk₀
  have hmain : ∀ d : ℕ, ∀ C ∈ matSet a₀ D, Rejects X (approx (lengthAR R a₀ + d) C) A₀ := by
    intro d C hC
    induction d with
    | zero =>
      rw [Nat.add_zero, (mem_matSet_iff_le_and_approx_lengthAR.mp hC).2]
      exact hRej
    | succ d ih =>
      let m : ℕ := lengthAR R a₀ + d
      let b : AR := approx m C
      have hCD : C ≤ D := (mem_matSet_iff.mp hC).1
      have hCb : C ∈ matSet b D := mem_matSet_iff.mpr ⟨hCD, m, rfl⟩
      have hab : IsInitSegAR R a₀ b := by
        rw [← (mem_matSet_iff_le_and_approx_lengthAR.mp hC).2]
        exact isInitSegAR_approx (Nat.le_add_right _ _) C
      rcases WithTop.ne_top_iff_exists.mp
          (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr ⟨C, hCb⟩)) with ⟨k, hk⟩
      have hk_eq : depth D b = (k : ℕ∞) := hk.symm
      have hle_k₀ : k₀ ≤ k := by
        rw [← Nat.cast_le (α := ℕ∞), ← hdepthD_a₀, ← hk_eq]
        exact depth_mono_initSeg hab
      have hDk : depth (D_seq k) b = (k : ℕ∞) :=
        (depth_eq_of_mem_approxSet_left (le_of_eq hk_eq) (fusionLim_mem_approxSet hD k)).trans hk_eq
      have hC_succ : C ∈ matSet b (D_seq (k + 1)) :=
        matSet_mono_right b (fusionLim_le hD (k + 1)) hCb
      have hres := hstep k b hle_k₀ hDk ⟨hab, ih⟩ C hC_succ
      rwa [lengthAR_approx] at hres
  have hfor_m : ∀ C ∈ matSet a₀ D, ∀ m : ℕ, lengthAR R a₀ ≤ m → Rejects X (approx m C) A₀ := by
    intro C hC m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact hmain d C hC
  refine ⟨D, hlim, hfor_m, fun b hab ⟨C, hCb⟩ ↦ ?_⟩
  have hCa₀ : C ∈ matSet a₀ D :=
    matSet_subset_matSet_of_isInitSegAR hab le_rfl hCb
  have hRejb : Rejects X b A₀ := by
    rw [← (mem_matSet_iff_le_and_approx_lengthAR.mp hCb).2]
    exact hfor_m C hCa₀ (lengthAR R b) hab.lengthAR_le
  have hCbA₀ : (matSet b A₀).Nonempty := ⟨C, matSet_mono_right b (mem_approxSet_iff.mp hlim).1 hCb⟩
  rcases WithTop.ne_top_iff_exists.mp
      (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr hCbA₀)) with ⟨kb, hkb⟩
  exact ⟨hRejb, hRejb.not_accepts hkb.symm⟩

private lemma mem_isOpen_ellentuck_exists_basis
    {R : Type u} (tEll : TopologicalSpace R) (bEll : Set (Set R))
    (hb : @IsTopologicalBasis R tEll bEll) {U : Set R} (hU : @IsOpen R tEll U)
    {C : R} (hC : C ∈ U) :
    ∃ V ∈ bEll, C ∈ V ∧ V ⊆ U := by
  let _ : TopologicalSpace R := tEll
  exact hb.mem_nhds_iff.mp (hU.mem_nhds hC)

private lemma mem_interior_closure_ellentuck_exists_basis
    {R : Type u} (tEll : TopologicalSpace R) (bEll : Set (Set R))
    (hb : @IsTopologicalBasis R tEll bEll) {X : Set R} {C : R}
    (hC : C ∈ @interior R tEll (@closure R tEll X)) :
    ∃ V ∈ bEll, C ∈ V ∧ V ⊆ @closure R tEll X := by
  let _ : TopologicalSpace R := tEll
  exact hb.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hC)

private lemma isNowhereDense_of_forall_notMem_interior_closure
    {R : Type u} (tEll : TopologicalSpace R) {X : Set R}
    (h : ∀ C, C ∉ @interior R tEll (@closure R tEll X)) :
    @IsNowhereDense R tEll X := by
  let _ : TopologicalSpace R := tEll
  rw [IsNowhereDense, Set.eq_empty_iff_forall_notMem]
  exact h

/-- Every `ellentuckTopology R`-open subset of `R` is completely Ramsey. -/
theorem isCompletelyRamsey_of_isOpen_ellentuckTopology {U : Set R}
    (hU : @IsOpen R (ellentuckTopology R) U) : IsCompletelyRamsey U := by
  have hbasis := isTopologicalBasis_ellentuckBasis (R := R)
  intro a₀ B₀ k₀ hk₀
  obtain ⟨A, hAB₀, hDec⟩ := exists_approxSet_forall_decides U hk₀
  have hk₀_A : depth A a₀ = (k₀ : ℕ∞) := (depth_eq_of_mem_approxSet (le_of_eq hk₀) hAB₀).trans hk₀
  rcases hDec a₀ (isInitSegAR_refl R a₀) (depth_lt_top_iff_matSet_nonempty.mp
      (hk₀_A ▸ ENat.natCast_lt_top k₀)) with hAcc | hRej
  · exact ⟨A, hAB₀, Or.inl hAcc⟩
  · obtain ⟨D, hDA, _, hfor⟩ := hRej.exists_approxSet_forall_rejects hk₀_A hDec
    refine ⟨D, mem_approxSet_trans hDA hAB₀, Or.inr (Set.disjoint_left.mpr fun C hCD hCU ↦ ?_)⟩
    obtain ⟨_, hmem, hCtW, htWU⟩ :=
      mem_isOpen_ellentuck_exists_basis (ellentuckTopology R) (ellentuckBasis R) hbasis hU hCU
    obtain ⟨t, W, _, rfl⟩ := mem_ellentuckBasis_iff.mp hmem
    let m : ℕ := max (lengthAR R a₀) (lengthAR R t)
    let u : AR := approx m C
    have hau : IsInitSegAR R a₀ u := by
      rw [← (mem_matSet_iff_le_and_approx_lengthAR.mp hCD).2]
      exact isInitSegAR_approx (le_max_left _ _) C
    have hCu : C ∈ matSet u D := mem_matSet_iff.mpr ⟨(mem_matSet_iff.mp hCD).1, m, rfl⟩
    have hCuA : (matSet u C).Nonempty := ⟨C, mem_matSet_iff.mpr ⟨le_rfl, m, rfl⟩⟩
    have hCA : C ≤ A := le_trans (mem_matSet_iff.mp hCD).1 (mem_approxSet_iff.mp hDA).1
    have hAcc_C : Accepts U u C := fun E hEC ↦ by
      apply htWU
      rw [mem_matSet_iff_le_and_approx_lengthAR] at hCtW hEC ⊢
      refine ⟨le_trans hEC.1 hCtW.1, ?_⟩
      rw [lengthAR_approx] at hEC
      exact (approx_eq_of_approx_eq_of_le hEC.2 (le_max_right _ _)).trans hCtW.2
    rcases WithTop.ne_top_iff_exists.mp
        (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr
          (hCuA.mono (matSet_mono_right u hCA)))) with ⟨ku, hku⟩
    exact (rejects_iff_forall_le_not_accepts hku.symm).mp (hfor u hau ⟨C, hCu⟩).1 C hCA
      hCuA hAcc_C

/-- Every metric-open subset of `R` is completely Ramsey. -/
theorem isCompletelyRamsey_of_isOpen {U : Set R} (hU : IsOpen U) : IsCompletelyRamsey U :=
  isCompletelyRamsey_of_isOpen_ellentuckTopology (ellentuckTopology_le_instTopologicalSpace U hU)

/-- `IsRamseyNull` is closed under countable unions. -/
theorem IsRamseyNull.iUnion {X : ℕ → Set R} (hX : ∀ n : ℕ, IsRamseyNull (X n)) :
    IsRamseyNull (⋃ n : ℕ, X n) := by
  intro a₀ B₀ k₀ _
  let Q : ℕ → AR → R → Prop := fun k b A ↦ ∀ i ≤ k, Disjoint (matSet b A) (X i)
  have hQ_mono : ∀ (k : ℕ) (b : AR) {A A' : R}, A' ≤ A → Q k b A → Q k b A' :=
    fun _ b _ _ hle hQ i hik ↦ (hQ i hik).mono_left (matSet_mono_right b hle)
  have hstep : ∀ (k : ℕ) (B : R) (b : AR), k₀ ≤ k → B ≤ B₀ → depth B b = (k : ℕ∞) →
      ∃ B' ∈ approxSet k B, Q k b B' := by
    intro k B b _ _ hb
    have hrec : ∀ m : ℕ, ∃ B' ∈ approxSet k B, ∀ i < m, Disjoint (matSet b B') (X i) := by
      intro m
      induction m with
      | zero => exact ⟨B, self_mem_approxSet k B, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
      | succ m ih =>
        obtain ⟨B₁, hB₁B, hdisj₁⟩ := ih
        have hB₁_depth : depth B₁ b = (k : ℕ∞) :=
          (depth_eq_of_mem_approxSet (le_of_eq hb) hB₁B).trans hb
        obtain ⟨B₂, hB₂B₁, hdisj₂⟩ := hX m b B₁ k hB₁_depth
        refine ⟨B₂, mem_approxSet_trans hB₂B₁ hB₁B, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact (hdisj₁ i hlt).mono_left (matSet_mono_right b (mem_approxSet_iff.mp hB₂B₁).1)
        · exact hdisj₂
    obtain ⟨B', hB'B, hdisj⟩ := hrec (k + 1)
    exact ⟨B', hB'B, fun i hi ↦ hdisj i (Nat.lt_succ_of_le hi)⟩
  obtain ⟨A, hA, _, hlim, hQ⟩ := exists_fusionSeq_of_depth_step Q hQ_mono B₀ k₀ hstep
  refine ⟨fusionLim hA, hlim, Set.disjoint_left.mpr fun C hC hCU ↦ ?_⟩
  obtain ⟨i, hCi⟩ := Set.mem_iUnion.mp hCU
  have hfreq := frequently_mem_matSet_of_mem_cone_fusionLim hA (matSet_subset_cone a₀ _ hC)
  obtain ⟨n, hn_ge, s, hs_depth, hCs⟩ :=
    (Filter.frequently_atTop.mp hfreq) (max k₀ i)
  have hC_succ : C ∈ matSet s (A (n + 1)) :=
    mem_matSet_iff.mpr ⟨le_trans (mem_cone_iff.mp (matSet_subset_cone a₀ _ hC))
      (fusionLim_le hA (n + 1)), (mem_matSet_iff.mp hCs).2⟩
  exact Set.disjoint_left.mp
    (hQ n s (le_trans (le_max_left k₀ i) hn_ge) hs_depth i (le_trans (le_max_right k₀ i) hn_ge))
    hC_succ hCi

/-- **Ellentuck's nowhere-dense characterization**: `X : Set R` is Ramsey-null iff `X` is
nowhere dense in `ellentuckTopology R`. -/
theorem isRamseyNull_iff_isNowhereDense_ellentuckTopology {X : Set R} :
    IsRamseyNull X ↔ @IsNowhereDense R (ellentuckTopology R) X := by
  have hbasis := isTopologicalBasis_ellentuckBasis (R := R)
  have hopen_mat : ∀ a B, @IsOpen R (ellentuckTopology R) (matSet a B) :=
    isOpen_ellentuckTopology_matSet
  have hCR_open : ∀ U, @IsOpen R (ellentuckTopology R) U → IsCompletelyRamsey U :=
    fun _ hU ↦ isCompletelyRamsey_of_isOpen_ellentuckTopology hU
  constructor
  · intro hX
    refine isNowhereDense_of_forall_notMem_interior_closure (ellentuckTopology R) fun C hC ↦ ?_
    obtain ⟨_, hmem, -, hsub⟩ := mem_interior_closure_ellentuck_exists_basis
      (ellentuckTopology R) (ellentuckBasis R) hbasis hC
    obtain ⟨a, B, hne, rfl⟩ := mem_ellentuckBasis_iff.mp hmem
    rcases WithTop.ne_top_iff_exists.mp
        (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr hne)) with ⟨k, hk⟩
    obtain ⟨A, hAB, hdisj⟩ := hX a B k hk.symm
    obtain ⟨W, hW⟩ := matSet_nonempty_of_depth_le (le_of_eq hk.symm) hAB
    have hW_cl : W ∈ @closure R (ellentuckTopology R) X :=
      hsub (matSet_mono_right a (mem_approxSet_iff.mp hAB).1 hW)
    obtain ⟨V, hVA, hVX⟩ :=
      (@mem_closure_iff R (ellentuckTopology R) W X).mp hW_cl (matSet a A) (hopen_mat a A) hW
    exact Set.disjoint_left.mp hdisj hVA hVX
  · intro hnd a B k hk
    have hU_open : @IsOpen R (ellentuckTopology R) (@closure R (ellentuckTopology R) X)ᶜ :=
      (@isClosed_closure R (ellentuckTopology R) X).isOpen_compl
    have hU_dense : @Dense R (ellentuckTopology R) (@closure R (ellentuckTopology R) X)ᶜ :=
      (@interior_eq_empty_iff_dense_compl R (ellentuckTopology R)
        (@closure R (ellentuckTopology R) X)).mp hnd
    obtain ⟨A, hAB, hA⟩ := hCR_open _ hU_open a B k hk
    rcases hA with hsub | hdisj
    · exact ⟨A, hAB, Set.subset_compl_iff_disjoint_right.mp
        (hsub.trans (Set.compl_subset_compl.mpr (@subset_closure R (ellentuckTopology R) X)))⟩
    · exfalso
      obtain ⟨W, hWA, hWU⟩ := @Dense.inter_open_nonempty R (ellentuckTopology R) _ hU_dense
        (matSet a A) (hopen_mat a A) (matSet_nonempty_of_depth_le (le_of_eq hk) hAB)
      exact Set.disjoint_left.mp hdisj hWA hWU

/-- **Ellentuck's meager-collapse theorem**: `X : Set R` is Ramsey-null iff `X` is meager in
`ellentuckTopology R`. -/
theorem isRamseyNull_iff_isMeagre_ellentuckTopology {X : Set R} :
    IsRamseyNull X ↔ @IsMeagre R (ellentuckTopology R) X := by
  have hnd_iff : ∀ S : Set R, IsRamseyNull S ↔ @IsNowhereDense R (ellentuckTopology R) S :=
    fun _ ↦ isRamseyNull_iff_isNowhereDense_ellentuckTopology
  constructor
  · intro h
    exact @IsNowhereDense.isMeagre R (ellentuckTopology R) X ((hnd_iff X).mp h)
  · intro h
    obtain ⟨S, hS_nd, hS_cnt, hsub⟩ :=
      (@isMeagre_iff_countable_union_isNowhereDense R (ellentuckTopology R) X).mp h
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · rw [Set.sUnion_empty] at hsub
      exact isRamseyNull_empty.mono hsub
    · obtain ⟨f, rfl⟩ := hS_cnt.exists_eq_range hSne
      rw [Set.sUnion_range] at hsub
      exact (IsRamseyNull.iUnion (X := f) fun n ↦
        (hnd_iff (f n)).mpr (hS_nd (f n) (Set.mem_range_self n))).mono hsub

/-- `(R, ellentuckTopology R)` is a Baire space. -/
theorem baireSpace_ellentuckTopology : @BaireSpace R (ellentuckTopology R) := by
  have hnd_iff : ∀ S : Set R, IsRamseyNull S ↔ @IsNowhereDense R (ellentuckTopology R) S :=
    fun _ ↦ isRamseyNull_iff_isNowhereDense_ellentuckTopology
  have hnull_compl : ∀ (f : ℕ → Set R),
      (∀ n, @IsOpen R (ellentuckTopology R) (f n)) →
      (∀ n, @Dense R (ellentuckTopology R) (f n)) →
      IsRamseyNull (⋃ n, (f n)ᶜ) := fun f hf_open hf_dense ↦
    IsRamseyNull.iUnion fun n ↦ (hnd_iff (f n)ᶜ).mpr <| by
      let _ : TopologicalSpace R := ellentuckTopology R
      rw [IsNowhereDense, (hf_open n).isClosed_compl.closure_eq, interior_compl,
        (hf_dense n).closure_eq, Set.compl_univ]
  refine @BaireSpace.mk R (ellentuckTopology R) fun f hf_open hf_dense ↦ ?_
  have hnd_union : @IsNowhereDense R (ellentuckTopology R) (⋃ n, (f n)ᶜ) :=
    (hnd_iff _).mp (hnull_compl f hf_open hf_dense)
  let _ : TopologicalSpace R := ellentuckTopology R
  have hd_cl : Dense (closure (⋃ n, (f n)ᶜ))ᶜ := interior_eq_empty_iff_dense_compl.mp hnd_union
  refine hd_cl.mono fun X hX ↦ Set.mem_iInter.mpr fun n ↦ ?_
  by_contra hfn
  exact hX (subset_closure (Set.mem_iUnion.mpr ⟨n, hfn⟩))

/-- `IsCompletelyRamsey` is closed under countable unions. -/
theorem IsCompletelyRamsey.iUnion {X : ℕ → Set R} (hX : ∀ n : ℕ, IsCompletelyRamsey (X n)) :
    IsCompletelyRamsey (⋃ n : ℕ, X n) := by
  intro a₀ B₀ k₀ hk₀
  let Q : ℕ → AR → R → Prop := fun k b A ↦
    ∀ i ≤ k, matSet b A ⊆ X i ∨ Disjoint (matSet b A) (X i)
  have hQ_mono : ∀ (k : ℕ) (b : AR) {A A' : R}, A' ≤ A → Q k b A → Q k b A' :=
    fun _ b _ _ hle hQ i hik ↦ (hQ i hik).imp
      (fun hsub ↦ (matSet_mono_right b hle).trans hsub)
      (fun hdisj ↦ hdisj.mono_left (matSet_mono_right b hle))
  have hstep : ∀ (k : ℕ) (B : R) (b : AR), k₀ ≤ k → B ≤ B₀ → depth B b = (k : ℕ∞) →
      ∃ B' ∈ approxSet k B, Q k b B' := by
    intro k B b _ _ hb
    have hrec : ∀ m : ℕ, ∃ B' ∈ approxSet k B,
        ∀ i < m, matSet b B' ⊆ X i ∨ Disjoint (matSet b B') (X i) := by
      intro m
      induction m with
      | zero => exact ⟨B, self_mem_approxSet k B, fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
      | succ m ih =>
        obtain ⟨B₁, hB₁B, hdisj₁⟩ := ih
        have hB₁_depth : depth B₁ b = (k : ℕ∞) :=
          (depth_eq_of_mem_approxSet (le_of_eq hb) hB₁B).trans hb
        obtain ⟨B₂, hB₂B₁, hdisj₂⟩ := hX m b B₁ k hB₁_depth
        refine ⟨B₂, mem_approxSet_trans hB₂B₁ hB₁B, fun i hi ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact (hdisj₁ i hlt).imp
            (fun hsub ↦ (matSet_mono_right b (mem_approxSet_iff.mp hB₂B₁).1).trans hsub)
            (fun hdisj ↦ hdisj.mono_left (matSet_mono_right b (mem_approxSet_iff.mp hB₂B₁).1))
        · exact hdisj₂
    obtain ⟨B', hB'B, hdisj⟩ := hrec (k + 1)
    exact ⟨B', hB'B, fun i hi ↦ hdisj i (Nat.lt_succ_of_le hi)⟩
  obtain ⟨A, hA, _, hlimA, hQ⟩ := exists_fusionSeq_of_depth_step Q hQ_mono B₀ k₀ hstep
  let A_inf : R := fusionLim hA
  have hk₀_A : depth A_inf a₀ = (k₀ : ℕ∞) :=
    (depth_eq_of_mem_approxSet (le_of_eq hk₀) hlimA).trans hk₀
  obtain ⟨A', hA'A, hDec⟩ := exists_approxSet_forall_decides (⋃ n, X n) hk₀_A
  have hk₀_A' : depth A' a₀ = (k₀ : ℕ∞) :=
    (depth_eq_of_mem_approxSet (le_of_eq hk₀_A) hA'A).trans hk₀_A
  rcases hDec a₀ (isInitSegAR_refl R a₀) (depth_lt_top_iff_matSet_nonempty.mp
      (hk₀_A' ▸ ENat.natCast_lt_top k₀)) with hAcc | hRej
  · exact ⟨A', mem_approxSet_trans hA'A hlimA, Or.inl hAcc⟩
  · obtain ⟨D, hDA', hfor_m, _⟩ := hRej.exists_approxSet_forall_rejects hk₀_A' hDec
    refine ⟨D, mem_approxSet_trans hDA' (mem_approxSet_trans hA'A hlimA),
      Or.inr (Set.disjoint_left.mpr fun C hCD hCX ↦ ?_)⟩
    obtain ⟨i, hCi⟩ := Set.mem_iUnion.mp hCX
    let N₀ : ℕ := max (max k₀ i)
      ((Finset.range (lengthAR R a₀)).sup (fun m ↦ (depth A_inf (approx m C)).toNat) + 1)
    have hfreq := frequently_mem_matSet_of_mem_cone_fusionLim hA
      (cone_mono (le_trans (mem_approxSet_iff.mp hDA').1 (mem_approxSet_iff.mp hA'A).1)
        (matSet_subset_cone a₀ D hCD))
    obtain ⟨n, hn_ge, s, hs_depth, hCs⟩ := (Filter.frequently_atTop.mp hfreq) N₀
    have hn_k₀ : k₀ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn_ge)
    have hn_i : i ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn_ge)
    have hlen_le : lengthAR R a₀ ≤ lengthAR R s := by
      by_contra hlt
      have hm_lt : lengthAR R s < lengthAR R a₀ := lt_of_not_ge hlt
      have hs_eq : approx (lengthAR R s) C = s :=
        (mem_matSet_iff_le_and_approx_lengthAR.mp hCs).2
      have hdepth_inf : depth A_inf s = (n : ℕ∞) :=
        (depth_eq_of_mem_approxSet (le_of_eq hs_depth) (fusionLim_mem_approxSet hA n)).trans
          hs_depth
      have hle_sup : n ≤ (Finset.range (lengthAR R a₀)).sup
          (fun m ↦ (depth A_inf (approx m C)).toNat) := by
        have htoNat : (depth A_inf (approx (lengthAR R s) C)).toNat = n := by
          rw [hs_eq, hdepth_inf]
          rfl
        rw [← htoNat]
        exact Finset.le_sup (f := fun m ↦ (depth A_inf (approx m C)).toNat)
          (Finset.mem_range.mpr hm_lt)
      have hcontra : n < N₀ :=
        lt_of_le_of_lt hle_sup (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
      exact (lt_of_lt_of_le hcontra hn_ge).false
    have hCs_inf : C ∈ matSet s A_inf :=
      mem_matSet_iff.mpr ⟨le_trans (mem_matSet_iff.mp hCD).1
        (le_trans (mem_approxSet_iff.mp hDA').1 (mem_approxSet_iff.mp hA'A).1),
        (mem_matSet_iff.mp hCs).2⟩
    have hCs_succ : C ∈ matSet s (A (n + 1)) :=
      matSet_mono_right s (fusionLim_le hA (n + 1)) hCs_inf
    rcases hQ n s hn_k₀ hs_depth i hn_i with hsub | hdisj
    · have hAcc_s : Accepts (⋃ m, X m) s A_inf :=
        ((matSet_mono_right s (fusionLim_le hA (n + 1))).trans hsub).trans (Set.subset_iUnion X i)
      have hRej_s : Rejects (⋃ m, X m) s A' := by
        rw [← (mem_matSet_iff_le_and_approx_lengthAR.mp hCs).2]
        exact hfor_m C hCD (lengthAR R s) hlen_le
      have hdepth_sA' : (matSet s A').Nonempty :=
        ⟨C, matSet_mono_right s (mem_approxSet_iff.mp hDA').1
          (mem_matSet_iff.mpr ⟨(mem_matSet_iff.mp hCD).1, (mem_matSet_iff.mp hCs).2⟩)⟩
      rcases WithTop.ne_top_iff_exists.mp
          (lt_top_iff_ne_top.mp (depth_lt_top_iff_matSet_nonempty.mpr hdepth_sA')) with ⟨ks, hks⟩
      exact hRej_s.not_accepts hks.symm (hAcc_s.mono_approxSet hA'A)
    · exact Set.disjoint_left.mp hdisj hCs_succ hCi

theorem IsCompletelyRamsey.iInter {X : ℕ → Set R} (hX : ∀ n : ℕ, IsCompletelyRamsey (X n)) :
    IsCompletelyRamsey (⋂ n : ℕ, X n) := by
  rw [← isCompletelyRamsey_compl_iff, Set.compl_iInter]
  exact IsCompletelyRamsey.iUnion fun n ↦ (hX n).compl

theorem IsCompletelyRamsey.union {X Y : Set R}
    (hX : IsCompletelyRamsey X) (hY : IsCompletelyRamsey Y) : IsCompletelyRamsey (X ∪ Y) := by
  have hEq : X ∪ Y = ⋃ n : ℕ, if n = 0 then X else Y := by
    ext A
    simp only [Set.mem_union, Set.mem_iUnion]
    exact ⟨fun h ↦ h.elim (fun hA ↦ ⟨0, by simp [hA]⟩) (fun hA ↦ ⟨1, by simp [hA]⟩),
      fun ⟨n, hn⟩ ↦ by split_ifs at hn with h0 <;> [exact Or.inl hn; exact Or.inr hn]⟩
  rw [hEq]
  refine IsCompletelyRamsey.iUnion fun n ↦ ?_
  split_ifs <;> assumption

theorem IsCompletelyRamsey.inter {X Y : Set R}
    (hX : IsCompletelyRamsey X) (hY : IsCompletelyRamsey Y) : IsCompletelyRamsey (X ∩ Y) := by
  rw [← isCompletelyRamsey_compl_iff, Set.compl_inter]
  exact hX.compl.union hY.compl

theorem IsCompletelyRamsey.sdiff {X Y : Set R}
    (hX : IsCompletelyRamsey X) (hY : IsCompletelyRamsey Y) : IsCompletelyRamsey (X \ Y) :=
  hX.inter hY.compl

/-- **Todorcevic's Abstract Ellentuck Theorem**: a subset `X : Set R` is completely Ramsey if and
only if `X` has the property of Baire (`BaireMeasurableSet`) in `ellentuckTopology R`. -/
theorem isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology {X : Set R} :
    IsCompletelyRamsey X ↔ @BaireMeasurableSet R (ellentuckTopology R) X := by
  have hopen_mat : ∀ a B, @IsOpen R (ellentuckTopology R) (matSet a B) :=
    isOpen_ellentuckTopology_matSet
  have hmeagre_iff : ∀ S : Set R, IsRamseyNull S ↔ @IsMeagre R (ellentuckTopology R) S :=
    fun _ ↦ isRamseyNull_iff_isMeagre_ellentuckTopology
  have hCR_open : ∀ U, @IsOpen R (ellentuckTopology R) U → IsCompletelyRamsey U :=
    fun _ hU ↦ isCompletelyRamsey_of_isOpen_ellentuckTopology hU
  constructor
  · intro hX
    have hnull : IsRamseyNull (X \ @interior R (ellentuckTopology R) X) := by
      intro a B k hk
      obtain ⟨A, hAB, hA⟩ := hX a B k hk
      refine ⟨A, hAB, ?_⟩
      rcases hA with hsub | hdisj
      · have hint : matSet a A ⊆ @interior R (ellentuckTopology R) X := by
          let _ : TopologicalSpace R := ellentuckTopology R
          exact interior_maximal hsub (hopen_mat a A)
        exact Set.disjoint_left.mpr fun C hCA hCdiff ↦ hCdiff.2 (hint hCA)
      · exact hdisj.mono_right Set.sdiff_subset
    have hmeagre : @IsMeagre R (ellentuckTopology R) (X \ @interior R (ellentuckTopology R) X) :=
      (hmeagre_iff _).mp hnull
    let _ : TopologicalSpace R := ellentuckTopology R
    rw [← Set.union_sdiff_cancel (interior_subset : interior X ⊆ X)]
    exact isOpen_interior.baireMeasurableSet.union hmeagre.baireMeasurableSet
  · intro hX
    have hres : ∃ U : Set R, @IsOpen R (ellentuckTopology R) U ∧
        @IsMeagre R (ellentuckTopology R) (X \ U) ∧
        @IsMeagre R (ellentuckTopology R) (U \ X) := by
      let _ : TopologicalSpace R := ellentuckTopology R
      obtain ⟨U, hU_open, hEq⟩ := BaireMeasurableSet.iff_residualEq_isOpen.mp hX
      have hmem : ∀ᶠ A in residual R, A ∈ X ↔ A ∈ U := Filter.eventuallyEqSet_iff.mp hEq
      exact ⟨U, hU_open, Filter.mem_of_superset hmem fun _ hA hdiff ↦ hdiff.2 (hA.mp hdiff.1),
        Filter.mem_of_superset hmem fun _ hA hdiff ↦ hdiff.2 (hA.mpr hdiff.1)⟩
    obtain ⟨U, hU_open, hXU_m, hUX_m⟩ := hres
    have hXU : IsCompletelyRamsey (X \ U) := ((hmeagre_iff _).mpr hXU_m).isCompletelyRamsey
    have hUX : IsCompletelyRamsey (U \ X) := ((hmeagre_iff _).mpr hUX_m).isCompletelyRamsey
    have hU_cr : IsCompletelyRamsey U := hCR_open U hU_open
    have hdecomp : X = (U \ (U \ X)) ∪ (X \ U) := by
      ext A; simp only [Set.mem_union, Set.mem_sdiff]; tauto
    rw [hdecomp]
    exact (hU_cr.sdiff hUX).union hXU

/-- Every metric-Borel subset of `R` is completely Ramsey. -/
theorem IsCompletelyRamsey.of_measurableSet [MeasurableSpace R] [BorelSpace R]
    {X : Set R} (hX : MeasurableSet X) : IsCompletelyRamsey X :=
  isCompletelyRamsey_iff_baireMeasurableSet_ellentuckTopology.mpr
    (baireMeasurableSet_ellentuckTopology_of_measurableSet hX)

end AbstractEllentuckTheorem

section FiniteBorelColorings

variable {R : Type u} {AR : Type v} [Preorder R] [TopologicalSpace R] [Preorder AR]
  [TopologicalRamseySpace R AR]

/-- **Finite Borel coloring Ramsey property (color form)**: for any metric-Borel coloring
`c : R → Fin k` and `depth A s = (n : ℕ∞)`, there exist `B ∈ approxSet n A` and `i : Fin k` such
that `c C = i` for all `C ∈ matSet s B`. -/
theorem exists_approxSet_color_monochromatic_of_depth_eq [MeasurableSpace R] [BorelSpace R]
    {k : ℕ} {c : R → Fin k} (hc : Measurable c) {A : R} {s : AR} {n : ℕ}
    (hsn : depth A s = (n : ℕ∞)) :
    ∃ B ∈ approxSet n A, ∃ i : Fin k, ∀ C ∈ matSet s B, c C = i := by
  have hstep : ∀ m : ℕ, ∃ B ∈ approxSet n A,
      (∃ i : Fin k, i.val < m ∧ ∀ C ∈ matSet s B, c C = i) ∨
        ∀ i : Fin k, i.val < m → Disjoint (matSet s B) (c ⁻¹' {i}) := by
    intro m
    induction m with
    | zero => exact ⟨A, self_mem_approxSet n A, Or.inr fun _ hi ↦ False.elim (Nat.not_lt_zero _ hi)⟩
    | succ m ih =>
      obtain ⟨B, hBA, hor⟩ := ih
      rcases hor with ⟨i, him, hmono⟩ | hdisj
      · exact ⟨B, hBA, Or.inl ⟨i, him.trans (Nat.lt_succ_self m), hmono⟩⟩
      · by_cases hmk : m < k
        · let i₀ : Fin k := ⟨m, hmk⟩
          have hB_depth : depth B s = (n : ℕ∞) :=
            (depth_eq_of_mem_approxSet (le_of_eq hsn) hBA).trans hsn
          have hCR : IsCompletelyRamsey (c ⁻¹' {i₀}) :=
            IsCompletelyRamsey.of_measurableSet (hc (MeasurableSet.singleton i₀))
          obtain ⟨B', hB'B, hB'⟩ := hCR s B n hB_depth
          refine ⟨B', mem_approxSet_trans hB'B hBA, ?_⟩
          rcases hB' with hsub | hdisj'
          · exact Or.inl ⟨i₀, Nat.lt_succ_self m, fun C hC ↦ hsub hC⟩
          · refine Or.inr fun i hi ↦ ?_
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | hEq
            · exact (hdisj i hlt).mono_left (matSet_mono_right s (mem_approxSet_iff.mp hB'B).1)
            · obtain rfl : i = i₀ := Fin.ext hEq
              exact hdisj'
        · exact ⟨B, hBA, Or.inr fun i _ ↦ hdisj i (lt_of_lt_of_le i.isLt (not_lt.mp hmk))⟩
  obtain ⟨B, hBA, hor⟩ := hstep k
  rcases hor with ⟨i, _, hmono⟩ | hdisj
  · exact ⟨B, hBA, i, hmono⟩
  · exfalso
    obtain ⟨C, hC⟩ := matSet_nonempty_of_depth_le (le_of_eq hsn) hBA
    exact Set.disjoint_left.mp (hdisj (c C) (c C).isLt) hC rfl

/-- **Finite Borel coloring Ramsey property (exact depth)**: for any metric-Borel coloring
`c : R → Fin k` and `depth A s = (n : ℕ∞)`, there exists `B ∈ approxSet n A` on which `c` is
constant across `matSet s B`. -/
theorem exists_approxSet_monochromatic_of_depth_eq [MeasurableSpace R] [BorelSpace R]
    {k : ℕ} {c : R → Fin k} (hc : Measurable c) {A : R} {s : AR} {n : ℕ}
    (hsn : depth A s = (n : ℕ∞)) :
    ∃ B ∈ approxSet n A, ∀ C ∈ matSet s B, ∀ C' ∈ matSet s B, c C = c C' := by
  obtain ⟨B, hBA, i, hmono⟩ := exists_approxSet_color_monochromatic_of_depth_eq hc hsn
  exact ⟨B, hBA, fun C hC C' hC' ↦ (hmono C hC).trans (hmono C' hC').symm⟩

/-- **Finite Borel coloring Ramsey property (`s ≤ approx n A` form)**: if `s ≤ approx n A`, then
for any metric-Borel coloring `c : R → Fin k`, there exist `d ≤ n` with `depth A s = (d : ℕ∞)` and
`B ∈ approxSet d A` on which `c` is constant across `matSet s B`. -/
theorem exists_approxSet_depth_monochromatic_of_le_approx [MeasurableSpace R] [BorelSpace R]
    {k : ℕ} {c : R → Fin k} (hc : Measurable c) {A : R} {s : AR} {n : ℕ}
    (hs : s ≤ approx n A) :
    ∃ (d : ℕ) (B : R), d ≤ n ∧ depth A s = (d : ℕ∞) ∧ B ∈ approxSet d A ∧
      ∀ C ∈ matSet s B, ∀ C' ∈ matSet s B, c C = c C' := by
  have hle : depth A s ≤ (n : ℕ∞) := depth_le_of_le_approx hs
  have hlt : depth A s < ⊤ := lt_of_le_of_lt hle (ENat.natCast_lt_top n)
  rcases WithTop.ne_top_iff_exists.mp (lt_top_iff_ne_top.mp hlt) with ⟨d, hd⟩
  have hd_eq : depth A s = (d : ℕ∞) := hd.symm
  obtain ⟨B, hBA, hmono⟩ := exists_approxSet_monochromatic_of_depth_eq hc hd_eq
  exact ⟨d, B, Nat.cast_le.mp (hd_eq ▸ hle), hd_eq, hBA, hmono⟩

end FiniteBorelColorings

section EllentuckSpaceInstance

open _root_.Descriptive

private lemma infSubNat_exists_initialFinset_eq (s : Finset ℕ) :
    ∃ A : InfSubNat, A.initialFinset s.card = s := by
  let Y : InfSubNat := InfSubNat.Ici (s.sup id + 1)
  have hsY : FinsetLtInfSub s Y := fun a ha b hb ↦ by
    have ha_le : a ≤ s.sup id := Finset.le_sup (f := id) ha
    have hb_ge : s.sup id + 1 ≤ b := InfSubNat.mem_Ici.mp hb
    omega
  let A : InfSubNat := InfSubNat.appendFinset s Y
  have hinit : IsNatInitialSegment s ↑A := InfSubNat.isNatInitialSegment_appendFinset hsY
  rw [isNatInitialSegment_coe_iff_eq_image_enum_Iio, ← InfSubNat.coe_initialFinset] at hinit
  exact ⟨A, (Finset.coe_injective hinit).symm⟩

private lemma infSubNat_enum_eq_of_initialFinset_eq {n : ℕ} {A B : InfSubNat}
    (h : A.initialFinset n = B.initialFinset n) : ∀ i < n, A.enum i = B.enum i := by
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro hi
    have hmemA : A.enum i ∈ A.initialFinset n :=
      InfSubNat.mem_initialFinset.mpr ⟨A.enum_mem i, A.enum_lt_enum.mpr hi⟩
    have hmemB : A.enum i ∈ (B.initialFinset n : Set ℕ) := by rw [← h]; exact hmemA
    rw [InfSubNat.coe_initialFinset, Set.mem_image] at hmemB
    obtain ⟨j, _, hj⟩ := hmemB
    rcases lt_trichotomy j i with hji | rfl | hij
    · exact False.elim ((Nat.ne_of_lt hji) (A.enum_injective ((ih j hji (hji.trans hi)).trans hj)))
    · exact hj.symm
    · have hlt : B.enum i < A.enum i := hj ▸ B.enum_lt_enum.mpr hij
      have hBi_mem : B.enum i ∈ B.initialFinset n :=
        InfSubNat.mem_initialFinset.mpr ⟨B.enum_mem i, B.enum_lt_enum.mpr hi⟩
      have hBi_memA : B.enum i ∈ (A.initialFinset n : Set ℕ) := by rw [h]; exact hBi_mem
      rw [InfSubNat.coe_initialFinset, Set.mem_image] at hBi_memA
      obtain ⟨k, _, hk⟩ := hBi_memA
      have hki : k < i := A.enum_lt_enum.mp (hk.symm ▸ hlt)
      exact False.elim
        ((Nat.ne_of_lt hki) (B.enum_injective ((ih k hki (hki.trans hi)).symm.trans hk)))

private lemma infSubNat_exists_initialFinset_superset (B : InfSubNat) (s : Finset ℕ) :
    (s : Set ℕ) ⊆ ↑B → ∃ m : ℕ, s ⊆ B.initialFinset m := by
  induction s using Finset.induction_on with
  | empty => intro _; exact ⟨0, Finset.empty_subset _⟩
  | insert x s _ ih =>
    intro hsub
    rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
    obtain ⟨m₁, hm₁⟩ := ih hsub.2
    obtain ⟨k, hk⟩ := B.mem_iff_exists_enum_eq.mp hsub.1
    refine ⟨max m₁ (k + 1), Finset.insert_subset_iff.mpr ⟨?_, ?_⟩⟩
    · rw [InfSubNat.mem_initialFinset, ← hk]
      exact ⟨B.enum_mem k,
        B.enum_lt_enum.mpr (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))⟩
    · intro y hy
      have hy₁ := InfSubNat.mem_initialFinset.mp (hm₁ hy)
      exact InfSubNat.mem_initialFinset.mpr
        ⟨hy₁.1, hy₁.2.trans_le (B.enum_le_enum.mpr (le_max_left _ _))⟩

private lemma infSubNat_initialFinset_of_downward_closed {d c : Finset ℕ} (hdc : d ⊆ c)
    (hd_closed : ∀ x ∈ d, ∀ y ∈ c, y < x → y ∈ d) :
    IsNatInitialSegment d ↑(InfSubNat.appendFinset c (InfSubNat.Ici (c.sup id + 1))) := by
  let Y : InfSubNat := InfSubNat.Ici (c.sup id + 1)
  have hcY : FinsetLtInfSub c Y := fun a ha b hb ↦ by
    have ha_le : a ≤ c.sup id := Finset.le_sup (f := id) ha
    have hb_ge : c.sup id + 1 ≤ b := InfSubNat.mem_Ici.mp hb
    omega
  by_cases hne : (c \ d).Nonempty
  · let k : ℕ := (c \ d).min' hne
    have hk_sdiff : k ∈ c \ d := Finset.min'_mem (c \ d) hne
    have hk_c : k ∈ c := (Finset.mem_sdiff.mp hk_sdiff).1
    have hk_nd : k ∉ d := (Finset.mem_sdiff.mp hk_sdiff).2
    refine Or.inr ⟨k, InfSubNat.mem_appendFinset_iff.mpr (Or.inl hk_c), Set.ext fun n ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, SetLike.mem_coe, InfSubNat.mem_appendFinset_iff]
    refine ⟨fun hn ↦ ⟨Or.inl (hdc hn), lt_of_not_ge fun hkn ↦ ?_⟩, fun ⟨hnC, hnk⟩ ↦ ?_⟩
    · rcases hkn.eq_or_lt with rfl | hlt
      · exact hk_nd hn
      · exact hk_nd (hd_closed n hn k hk_c hlt)
    · have hnc : n ∈ c := hnC.resolve_right fun hnY ↦ by
        have hk_le : k ≤ c.sup id := Finset.le_sup (f := id) hk_c
        have hn_ge : c.sup id + 1 ≤ n := InfSubNat.mem_Ici.mp hnY
        omega
      by_contra hnd
      exact (Finset.min'_le (c \ d) n (Finset.mem_sdiff.mpr ⟨hnc, hnd⟩)).not_gt hnk
  · rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hne
    rw [Finset.Subset.antisymm hdc hne]
    exact InfSubNat.isNatInitialSegment_appendFinset hcY

private lemma infSubNat_mem_initialFinset_of_depth {B C : InfSubNat} {a : Finset ℕ} {k l : ℕ}
    (hk1 : a ⊆ B.initialFinset k) (hk2 : ∀ j < k, ¬ a ⊆ B.initialFinset j)
    (hC : C.initialFinset l = a) : ∀ x ∈ B.initialFinset k, x ∈ C → x ∈ a := by
  intro x hxBk hxC
  cases k with
  | zero =>
    rw [Finset.card_eq_zero.mp (B.card_initialFinset 0)] at hxBk
    exact False.elim (Finset.notMem_empty x hxBk)
  | succ k' =>
    have hnot : ¬ a ⊆ B.initialFinset k' := hk2 k' (Nat.lt_succ_self k')
    rw [Finset.not_subset] at hnot
    obtain ⟨z, hza, hz_not⟩ := hnot
    have hz_mem : z ∈ B.initialFinset (k' + 1) := hk1 hza
    rw [InfSubNat.mem_initialFinset] at hz_mem hz_not
    have hz_eq : z = B.enum k' := le_antisymm
      (B.le_enum_of_lt_enum_succ hz_mem.2 hz_mem.1)
      (le_of_not_gt fun hlt ↦ hz_not ⟨hz_mem.1, hlt⟩)
    have hx_le_z : x ≤ z := hz_eq ▸ B.le_enum_of_lt_enum_succ
      (InfSubNat.mem_initialFinset.mp hxBk).2 (InfSubNat.mem_initialFinset.mp hxBk).1
    have hzC : z ∈ C.initialFinset l := hC ▸ hza
    rw [← hC, InfSubNat.mem_initialFinset]
    exact ⟨hxC, hx_le_z.trans_lt (InfSubNat.mem_initialFinset.mp hzC).2⟩

private lemma infSubNat_initialFinset_eq_of_isNatInitialSegment {s : Finset ℕ} {A : InfSubNat}
    (h : IsNatInitialSegment s ↑A) : A.initialFinset s.card = s := by
  rw [isNatInitialSegment_coe_iff_eq_image_enum_Iio, ← InfSubNat.coe_initialFinset] at h
  exact (Finset.coe_injective h).symm

/-- Canonical `TopologicalRamseySpace` structure on `Descriptive.InfSubNat` (`[ℕ]^∞`) with
approximations `Finset ℕ` via `Descriptive.InfSubNat.initialFinset`. -/
noncomputable instance instTopologicalRamseySpaceInfSubNat :
    TopologicalRamseySpace InfSubNat (Finset ℕ) where
  nonempty_space := ⟨InfSubNat.univ⟩
  approx n X := X.initialFinset n
  surj_approx s := by
    obtain ⟨A, hA⟩ := infSubNat_exists_initialFinset_eq s
    exact ⟨s.card, A, hA⟩
  approx_zero_eq A B :=
    (Finset.card_eq_zero.mp (A.card_initialFinset 0)).trans
      (Finset.card_eq_zero.mp (B.card_initialFinset 0)).symm
  eq_of_forall_approx_eq {A B} h := by
    refine SetLike.ext fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨i, rfl⟩ := A.mem_iff_exists_enum_eq.mp hx
      have hmem : A.enum i ∈ A.initialFinset (i + 1) :=
        InfSubNat.mem_initialFinset.mpr ⟨A.enum_mem i, A.enum_lt_enum.mpr (Nat.lt_succ_self i)⟩
      exact (InfSubNat.mem_initialFinset.mp (h (i + 1) ▸ hmem)).1
    · obtain ⟨i, rfl⟩ := B.mem_iff_exists_enum_eq.mp hx
      have hmem : B.enum i ∈ B.initialFinset (i + 1) :=
        InfSubNat.mem_initialFinset.mpr ⟨B.enum_mem i, B.enum_lt_enum.mpr (Nat.lt_succ_self i)⟩
      exact (InfSubNat.mem_initialFinset.mp ((h (i + 1)).symm ▸ hmem)).1
  approx_eq_imp {n m A B} h := by
    have hcard : n = m := by simpa using congrArg Finset.card h
    subst hcard
    refine ⟨rfl, fun i hi ↦ ?_⟩
    have henum := infSubNat_enum_eq_of_initialFinset_eq h
    apply Finset.coe_injective
    rw [A.coe_initialFinset, B.coe_initialFinset]
    ext x
    simp only [Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨j, hji, hj⟩ ↦ ⟨j, hji, (henum j (hji.trans hi)).symm.trans hj⟩,
      fun ⟨j, hji, hj⟩ ↦ ⟨j, hji, (henum j (hji.trans hi)).trans hj⟩⟩
  finite_le_fin b := b.powerset.finite_toSet.subset fun a ha ↦ Finset.mem_powerset.mpr ha
  le_iff_forall_exists_approx_le {A B} := by
    rw [InfSubNat.le_iff_subset]
    constructor
    · intro hAB n
      refine infSubNat_exists_initialFinset_superset B (A.initialFinset n) fun x hx ↦ ?_
      exact hAB (InfSubNat.mem_initialFinset.mp (Finset.mem_coe.mp hx)).1
    · intro h x hx
      obtain ⟨k, rfl⟩ := A.mem_iff_exists_enum_eq.mp hx
      obtain ⟨m, hm⟩ := h (k + 1)
      exact (InfSubNat.mem_initialFinset.mp (hm (InfSubNat.mem_initialFinset.mpr
        ⟨A.enum_mem k, A.enum_lt_enum.mpr (Nat.lt_succ_self k)⟩))).1
  exists_initSeg_le_of_initSeg_of_le {a b c} hInit hbc := by
    rcases hInit with ⟨n, m, B, hnm, rfl, rfl⟩
    have hac : B.initialFinset n ⊆ c := Finset.Subset.trans (fun x hx ↦ by
      have hx' := InfSubNat.mem_initialFinset.mp hx
      exact InfSubNat.mem_initialFinset.mpr ⟨hx'.1, hx'.2.trans_le (B.enum_le_enum.mpr hnm)⟩) hbc
    let d : Finset ℕ := if (B.initialFinset n).Nonempty then
      c.filter (· ≤ (B.initialFinset n).sup id) else ∅
    have had : B.initialFinset n ⊆ d := by
      by_cases hne : (B.initialFinset n).Nonempty
      · simp only [d, hne, ↓reduceIte, Finset.subset_iff, Finset.mem_filter]
        exact fun x hx ↦ ⟨hac hx, Finset.le_sup (f := id) hx⟩
      · have hne' : B.initialFinset n = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp [d, hne']
    have hdc : d ⊆ c := by
      by_cases hne : (B.initialFinset n).Nonempty <;> simp [d, hne, Finset.filter_subset]
    have hd_closed : ∀ x ∈ d, ∀ y ∈ c, y < x → y ∈ d := fun x hx y hyc hyx ↦ by
      by_cases hne : (B.initialFinset n).Nonempty
      · simp only [d, hne, ↓reduceIte, Finset.mem_filter] at hx ⊢
        exact ⟨hyc, hyx.le.trans hx.2⟩
      · simp [d, hne] at hx
    let Y : InfSubNat := InfSubNat.Ici (c.sup id + 1)
    let C : InfSubNat := InfSubNat.appendFinset c Y
    have hcY : FinsetLtInfSub c Y := fun x hx y hy ↦ by
      have hx' : x ≤ c.sup id := Finset.le_sup (f := id) hx
      have hy' : c.sup id + 1 ≤ y := InfSubNat.mem_Ici.mp hy
      omega
    exact ⟨d, ⟨d.card, c.card, C, Finset.card_le_card hdc,
      infSubNat_initialFinset_eq_of_isNatInitialSegment
        (infSubNat_initialFinset_of_downward_closed hdc hd_closed),
      infSubNat_initialFinset_eq_of_isNatInitialSegment
        (InfSubNat.isNatInitialSegment_appendFinset hcY)⟩, had⟩
  matSet_nonempty_of_depth {B A a k} hak _ _ hAk := by
    let C : InfSubNat := InfSubNat.appendFinset a (A.dropFinset (B.initialFinset k))
    have hinit : IsNatInitialSegment a ↑C := InfSubNat.isNatInitialSegment_appendFinset
      ((A.finsetLtInfSub_dropFinset (B.initialFinset k)).mono_left hak)
    refine ⟨C, InfSubNat.le_iff_subset.mpr ?_, a.card,
      infSubNat_initialFinset_eq_of_isNatInitialSegment hinit⟩
    rw [InfSubNat.coe_appendFinset]
    exact Set.union_subset (fun x hx ↦
      (InfSubNat.mem_initialFinset.mp (hAk ▸ hak (Finset.mem_coe.mp hx))).1) (A.dropFinset_subset _)
  exists_matSet_subset_of_le {A B a k} hAB hne hak1 hak2 := by
    rcases hne with ⟨D, hDA, l, hDl⟩
    let A' : InfSubNat :=
      InfSubNat.appendFinset (B.initialFinset k) (A.dropFinset (B.initialFinset k))
    have hA'B : A' ≤ B := by
      rw [InfSubNat.le_iff_subset, InfSubNat.coe_appendFinset]
      exact Set.union_subset (fun x hx ↦ (InfSubNat.mem_initialFinset.mp hx).1)
        ((A.dropFinset_subset _).trans (InfSubNat.le_iff_subset.mp hAB))
    have hA'k : A'.initialFinset k = B.initialFinset k := by
      have h := infSubNat_initialFinset_eq_of_isNatInitialSegment
        (InfSubNat.isNatInitialSegment_appendFinset
          (A.finsetLtInfSub_dropFinset (B.initialFinset k)))
      simpa [InfSubNat.card_initialFinset] using h
    let C₀ : InfSubNat := InfSubNat.appendFinset a (A.dropFinset (B.initialFinset k))
    have hinitC₀ : IsNatInitialSegment a ↑C₀ := InfSubNat.isNatInitialSegment_appendFinset
      ((A.finsetLtInfSub_dropFinset (B.initialFinset k)).mono_left hak1)
    have hC₀A' : C₀ ≤ A' := by
      rw [InfSubNat.le_iff_subset, InfSubNat.coe_appendFinset, InfSubNat.coe_appendFinset]
      exact Set.union_subset_union_left _ (Finset.coe_subset.mpr hak1)
    refine ⟨A', hA'B, hA'k,
      ⟨C₀, hC₀A', a.card, infSubNat_initialFinset_eq_of_isNatInitialSegment hinitC₀⟩, ?_⟩
    rintro C ⟨hCA', n, hCn⟩
    refine ⟨InfSubNat.le_iff_subset.mpr fun x hxC ↦ ?_, n, hCn⟩
    have hxA' : x ∈ A' := InfSubNat.le_iff_subset.mp hCA' hxC
    rw [InfSubNat.mem_appendFinset_iff] at hxA'
    rcases hxA' with hxBk | hxDrop
    · exact InfSubNat.le_iff_subset.mp hDA
        (InfSubNat.mem_initialFinset.mp (hDl.symm ▸
          infSubNat_mem_initialFinset_of_depth hak1 hak2 hCn x hxBk hxC)).1
    · exact (InfSubNat.mem_dropFinset_iff.mp hxDrop).1
  pigeonhole_approx_succ {B D a k l} O _ hak1 hak2 := by
    let Y : InfSubNat := B.dropFinset (B.initialFinset k)
    let Y₁ : Set ℕ := {x : ℕ | x ∈ Y ∧ insert x a ∈ O}
    let Y₂ : Set ℕ := {x : ℕ | x ∈ Y ∧ insert x a ∉ O}
    have hUnion : (Y : Set ℕ) = Y₁ ∪ Y₂ := by
      ext x
      simp only [Y₁, Y₂, Set.mem_union, Set.mem_ofPred_eq, SetLike.mem_coe]
      exact ⟨fun hx ↦ (em _).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩),
        fun h ↦ h.elim And.left And.left⟩
    have hInf : Y₁.Infinite ∨ Y₂.Infinite := by
      rw [← Set.infinite_union, ← hUnion]; exact Y.infinite
    have hmk : ∀ (S : Set ℕ), S.Infinite → S ⊆ ↑Y →
        ∃ A : InfSubNat, A ≤ B ∧ A.initialFinset k = B.initialFinset k ∧
          ∀ C : InfSubNat, C ≤ A → C.initialFinset l = a → C.initialFinset (l + 1) =
            insert (C.enum l) a ∧ C.enum l ∈ S := by
      intro S hS hSY
      let Y' : InfSubNat := ⟨S, hS⟩
      let A : InfSubNat := InfSubNat.appendFinset (B.initialFinset k) Y'
      have hAB : A ≤ B := by
        rw [InfSubNat.le_iff_subset, InfSubNat.coe_appendFinset]
        exact Set.union_subset (fun x hx ↦ (InfSubNat.mem_initialFinset.mp hx).1)
          (fun x hx ↦ (InfSubNat.mem_dropFinset_iff.mp (hSY hx)).1)
      have hlt : FinsetLtInfSub (B.initialFinset k) Y' :=
        (B.finsetLtInfSub_dropFinset (B.initialFinset k)).mono_right
          (show (Y' : Set ℕ) ⊆ ↑Y from hSY)
      have hAk : A.initialFinset k = B.initialFinset k := by
        have h := infSubNat_initialFinset_eq_of_isNatInitialSegment
          (InfSubNat.isNatInitialSegment_appendFinset hlt)
        simpa [InfSubNat.card_initialFinset] using h
      refine ⟨A, hAB, hAk, fun C hCA hCl ↦ ?_⟩
      have hsucc : C.initialFinset (l + 1) = insert (C.enum l) a := by
        ext x
        simp only [InfSubNat.mem_initialFinset, Finset.mem_insert, ← hCl]
        refine ⟨fun ⟨hxC, hlt⟩ ↦ ?_, ?_⟩
        · rcases (C.le_enum_of_lt_enum_succ hlt hxC).eq_or_lt with hEq | hlt'
          · exact Or.inl hEq
          · exact Or.inr ⟨hxC, hlt'⟩
        · rintro (rfl | ⟨hxC, hlt⟩)
          · exact ⟨C.enum_mem l, C.enum_lt_enum.mpr (Nat.lt_succ_self l)⟩
          · exact ⟨hxC, hlt.trans (C.enum_lt_enum.mpr (Nat.lt_succ_self l))⟩
      have hCl_mem : C.enum l ∈ A := InfSubNat.le_iff_subset.mp hCA (C.enum_mem l)
      rw [InfSubNat.mem_appendFinset_iff] at hCl_mem
      have hCl_not_Bk : C.enum l ∉ B.initialFinset k := fun hBk ↦
        (InfSubNat.mem_initialFinset.mp (hCl ▸
          infSubNat_mem_initialFinset_of_depth hak1 hak2 hCl (C.enum l) hBk (C.enum_mem l))).2.false
      exact ⟨hsucc, hCl_mem.resolve_left hCl_not_Bk⟩
    rcases hInf with hY₁ | hY₂
    · obtain ⟨A, hAB, hAk, hC⟩ := hmk Y₁ hY₁ fun _ hx ↦ hx.1
      exact ⟨A, hAB, hAk, Or.inl fun C hCA hCl ↦ by
        obtain ⟨hsucc, hmem⟩ := hC C hCA hCl; rw [hsucc]; exact hmem.2⟩
    · obtain ⟨A, hAB, hAk, hC⟩ := hmk Y₂ hY₂ fun _ hx ↦ hx.1
      exact ⟨A, hAB, hAk, Or.inr fun C hCA hCl ↦ by
        obtain ⟨hsucc, hmem⟩ := hC C hCA hCl; rw [hsucc]; exact hmem.2⟩
  isOpen_iff_approx U := by
    constructor
    · intro hU A hAU
      obtain ⟨m, -, hm⟩ := hU.exists_initialFinset_infSubCylinder_subset hAU 0
      refine ⟨m, fun B hB ↦ hm ?_⟩
      rw [mem_infSubCylinder_iff, ← (hB : B.initialFinset m = A.initialFinset m)]
      exact B.isNatInitialSegment_initialFinset m
    · intro h
      rw [isOpen_iff_forall_mem_open]
      intro A hAU
      obtain ⟨n, hn⟩ := h A hAU
      refine ⟨infSubCylinder (A.initialFinset n), fun B hB ↦ hn ?_,
        isOpen_infSubCylinder _, A.isNatInitialSegment_initialFinset n⟩
      have hEq : B.initialFinset n = A.initialFinset n := by
        simpa [InfSubNat.card_initialFinset] using
          infSubNat_initialFinset_eq_of_isNatInitialSegment hB
      exact hEq
  closed_in_baire α hα := by
    let S : Set ℕ := ⋃ n : ℕ, (α n : Set ℕ)
    have hcard : ∀ n : ℕ, (α n).card = n := fun n ↦ by
      obtain ⟨A, hA⟩ := hα n; rw [← hA n le_rfl, InfSubNat.card_initialFinset]
    have hS_inf : S.Infinite := fun hfin ↦ by
      obtain ⟨_, _⟩ := hα (hfin.toFinset.card + 1)
      have hsub : α (hfin.toFinset.card + 1) ⊆ hfin.toFinset :=
        fun x hx ↦ hfin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨_, hx⟩)
      have hle := Finset.card_le_card hsub
      rw [hcard] at hle; omega
    refine ⟨⟨S, hS_inf⟩, fun n ↦ ?_⟩
    obtain ⟨A₁, hA₁⟩ := hα (n + 1)
    let k : ℕ := A₁.enum n
    have hk_S : k ∈ S := Set.mem_iUnion.mpr ⟨n + 1, (hA₁ (n + 1) le_rfl) ▸
      InfSubNat.mem_initialFinset.mpr ⟨A₁.enum_mem n, A₁.enum_lt_enum.mpr (Nat.lt_succ_self n)⟩⟩
    have hinit : IsNatInitialSegment (α n) ↑(⟨S, hS_inf⟩ : InfSubNat) := by
      refine Or.inr ⟨k, hk_S, Set.ext fun x ↦ ?_⟩
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, InfSubNat.mem_mk]
      constructor
      · intro hx
        exact ⟨Set.mem_iUnion.mpr ⟨n, hx⟩,
          (InfSubNat.mem_initialFinset.mp (hA₁ n (Nat.le_succ n) ▸ hx)).2⟩
      · rintro ⟨hxS, hxk⟩
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxS
        obtain ⟨A₂, hA₂⟩ := hα (max (n + 1) m)
        have henum_k : A₂.enum n = k := infSubNat_enum_eq_of_initialFinset_eq
          ((hA₂ (n + 1) (le_max_left _ _)).trans (hA₁ (n + 1) le_rfl).symm) n
          (Nat.lt_succ_self n)
        have hxA₂ : x ∈ A₂ :=
          (InfSubNat.mem_initialFinset.mp ((hA₂ m (le_max_right _ _)).symm ▸ hxm)).1
        rw [← hA₂ n (le_trans (Nat.le_succ n) (le_max_left _ _)), InfSubNat.mem_initialFinset,
          henum_k]
        exact ⟨hxA₂, hxk⟩
    simpa [hcard n] using infSubNat_initialFinset_eq_of_isNatInitialSegment hinit

@[simp, grind =]
lemma approx_infSubNat (n : ℕ) (X : InfSubNat) : approx n X = X.initialFinset n := by rfl

/-- On `Descriptive.InfSubNat`, `cone A` coincides with `Descriptive.infSubCube A`. -/
theorem cone_infSubNat_eq_infSubCube (A : InfSubNat) : cone A = infSubCube A := by
  ext X; simp only [mem_cone_iff, InfSubNat.le_iff_subset, mem_infSubCube_iff]

/-- On `Descriptive.InfSubNat`, `matSet s A` consists of all infinite subsets `X ⊆ A` having `s`
as an initial segment. -/
theorem matSet_infSubNat_eq (s : Finset ℕ) (A : InfSubNat) :
    matSet s A = {X : InfSubNat | IsNatInitialSegment s ↑X ∧ (↑X : Set ℕ) ⊆ ↑A} := by
  ext X
  simp only [mem_matSet_iff, InfSubNat.le_iff_subset, approx_infSubNat, Set.mem_ofPred_eq]
  rw [and_comm]
  refine and_congr_left fun _ ↦ ⟨?_, fun hinit ↦ ⟨s.card,
    infSubNat_initialFinset_eq_of_isNatInitialSegment hinit⟩⟩
  rintro ⟨n, rfl⟩
  exact X.isNatInitialSegment_initialFinset n

/-- On `Descriptive.InfSubNat`, `matSet t (InfSubNat.appendFinset t B)` coincides with
`Descriptive.ellentuckSet t B`. -/
theorem matSet_infSubNat_appendFinset (t : Finset ℕ) (B : InfSubNat) :
    matSet t (InfSubNat.appendFinset t B) = ellentuckSet t B := by
  rw [matSet_infSubNat_eq]
  ext X
  simp only [Set.mem_ofPred_eq, mem_ellentuckSet_iff, InfSubNat.coe_appendFinset,
    Set.sdiff_subset_iff]

/-- **Sharpness counterexample for `depth A s < n`**: on `Descriptive.InfSubNat`, the
metric-measurable coloring `c X = if 1 ∈ X then 0 else 1` and `s = {0} ≤ approx 2 InfSubNat.univ`
admit no `B ∈ approxSet 2 InfSubNat.univ` making `c` constant on `matSet {0} B`. -/
theorem not_forall_le_approx_exists_approxSet_monochromatic_infSubNat :
    let c : InfSubNat → Fin 2 := by classical exact fun X ↦ if (1 : ℕ) ∈ X then 0 else 1
    Measurable c ∧
      ({0} : Finset ℕ) ≤ approx 2 InfSubNat.univ ∧
      ¬ ∃ B ∈ approxSet 2 InfSubNat.univ,
        ∀ C ∈ matSet ({0} : Finset ℕ) B, ∀ C' ∈ matSet ({0} : Finset ℕ) B, c C = c C' := by
  classical
  let c : InfSubNat → Fin 2 := fun X ↦ if (1 : ℕ) ∈ X then 0 else 1
  have hc : Measurable c :=
    Measurable.ite (InfSubNat.isClopen_setOf_mem 1).isOpen.measurableSet
      measurable_const measurable_const
  have huniv_enum : InfSubNat.univ.enum = id := by
    have hEq : InfSubNat.univ = InfSubNat.ofStrictMono id strictMono_id := by ext x; simp
    rw [hEq, InfSubNat.enum_ofStrictMono]
  have hle : ({0} : Finset ℕ) ≤ approx 2 InfSubNat.univ := fun x hx ↦ by
    rw [Finset.mem_singleton.mp hx, approx_infSubNat, InfSubNat.mem_initialFinset, huniv_enum]
    exact ⟨InfSubNat.mem_univ 0, by decide⟩
  refine ⟨hc, hle, ?_⟩
  rintro ⟨B, hB, hmono⟩
  rw [mem_approxSet_iff, approx_infSubNat, approx_infSubNat] at hB
  have hmem2 : ∀ x < 2, x ∈ B := fun x hx ↦ by
    have hmem : x ∈ InfSubNat.univ.initialFinset 2 := by
      rw [InfSubNat.mem_initialFinset, huniv_enum]
      exact ⟨InfSubNat.mem_univ x, hx⟩
    exact (InfSubNat.mem_initialFinset.mp (hB.2 ▸ hmem)).1
  have h0B : (0 : ℕ) ∈ B := hmem2 0 (by decide)
  have h1B : (1 : ℕ) ∈ B := hmem2 1 (by decide)
  have hB0 : B.enum 0 = 0 := by
    have h0 := B.min_le h0B; rw [InfSubNat.min_eq_enum_zero] at h0; omega
  have hB1 : B.enum 1 = 1 := by
    have hlt0 : 0 < B.enum 1 := hB0 ▸ B.enum_lt_enum.mpr Nat.zero_lt_one
    have hmem_univ : B.enum 1 ∈ InfSubNat.univ.initialFinset 2 := by
      rw [← hB.2, InfSubNat.mem_initialFinset]
      exact ⟨B.enum_mem 1, B.enum_lt_enum.mpr (by decide)⟩
    rw [InfSubNat.mem_initialFinset, huniv_enum] at hmem_univ
    dsimp only [id] at hmem_univ
    omega
  let B' : InfSubNat := ⟨(B : Set ℕ) \ {1}, B.infinite.sdiff (Set.finite_singleton 1)⟩
  have hinit_singleton : ∀ (X : InfSubNat), 0 ∈ X → 1 ∉ X →
      X.initialFinset 1 = ({0} : Finset ℕ) := fun X h0 _ ↦ by
    have hX0 : X.enum 0 = 0 := by
      have h0' := X.min_le h0; rw [InfSubNat.min_eq_enum_zero] at h0'; omega
    ext x
    simp only [InfSubNat.mem_initialFinset, Finset.mem_singleton]
    exact ⟨fun ⟨hxX, hx_lt⟩ ↦ by
      have hle0 : x = 0 ∨ 0 < x := Nat.eq_zero_or_pos x
      rcases hle0 with rfl | hpos
      · rfl
      · exfalso
        have hlt' : X.enum 1 ≤ x := by
          by_contra hlt_x
          have := X.le_enum_of_lt_enum_succ (lt_of_not_ge hlt_x) hxX
          omega
        exact (hlt'.trans_lt hx_lt).false, fun hx0 ↦ hx0 ▸ ⟨h0, hX0.symm ▸ X.enum_lt_enum.mpr
          Nat.zero_lt_one⟩⟩
  have hB_mem : B ∈ matSet ({0} : Finset ℕ) B := by
    refine mem_matSet_iff.mpr ⟨le_rfl, 1, ?_⟩
    rw [approx_infSubNat]
    ext x
    simp only [InfSubNat.mem_initialFinset, Finset.mem_singleton]
    exact ⟨fun ⟨_, hlt⟩ ↦ by rw [hB1] at hlt; omega,
      fun hx0 ↦ hx0 ▸ ⟨h0B, hB1.symm ▸ Nat.zero_lt_one⟩⟩
  have hB'_mem : B' ∈ matSet ({0} : Finset ℕ) B :=
    mem_matSet_iff.mpr ⟨InfSubNat.le_iff_subset.mpr Set.sdiff_subset, 1,
      hinit_singleton B' ⟨h0B, by decide⟩ (fun h ↦ h.2 rfl)⟩
  have hEq : c B = c B' := hmono B hB_mem B' hB'_mem
  have hcB : c B = 0 := by simp [c, h1B]
  have hcB' : c B' = 1 := by simp [c, B']
  rw [hcB, hcB'] at hEq
  exact Fin.zero_ne_one hEq

end EllentuckSpaceInstance

end PaperLib.SetTheory.Ramsey.TopologicalRamseySpace
