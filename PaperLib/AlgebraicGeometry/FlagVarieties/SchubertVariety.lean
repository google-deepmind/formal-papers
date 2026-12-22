module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import PaperLib.GroupTheory.Perm.KBruhat
public import PaperLib.LinearAlgebra.Grassmannian.Basic

/-!
# Schubert Varieties, Opposite Flags, Richardson Varieties, and Projected Correspondences

Classical Schubert varieties $X_w(E_\bullet)$, the standard opposite complete flag $E_\bullet'$,
opposite Schubert varieties $X^u$, Richardson varieties $X_w^u = X_w \cap X^u$, coordinate
subspaces and rank-count splitting criteria, the two-step flag forgetful correspondence
$(\varphi, \pi, \psi)$, special Grassmannian Schubert varieties $Y_{(p)}$, and projected
Richardson varieties $Y_w^u \subseteq \mathrm{Gr}_K(m, K^n)$ and $Z_w^u \subseteq \mathbb{P}(K^n)$
over an arbitrary division ring $K$.

## Main declarations

- `Module.stdOppositeFlag`, `Module.stdOppositeFlag_def`, `Module.stdOppositeFlag_subspace`,
  `Module.mem_stdOppositeFlag_subspace_iff`, `Module.stdOppositeFlag_eq_mapEquiv`: standard
  opposite complete flag $E_\bullet'$.
- `Module.CompleteFlag.schubertVariety`, `stdSchubertVariety`, `oppSchubertVariety`,
  `richardsonVariety`, `coordFlag`, `coordSubspace`, `schubertVariety_one`,
  `schubertVariety_revPerm`, `schubertVariety_anti`, `coordFlag_mem_stdSchubertVariety_iff`,
  `coordFlag_mem_oppSchubertVariety_iff`, `coordFlag_mem_richardsonVariety_iff`,
  `stdCompleteFlag_inf_stdOppositeFlag_eq_bot`, `countGE`, `richardson_cut_bounds`,
  `subspace_splits_interval`, `richardsonVariety_nonempty_iff`: Schubert, opposite Schubert, and
  Richardson varieties with interval-splitting criteria.
- `Module.CompleteFlag.toGrassmannian`, `toTwoStepFlag`, `PartialFlag.twoStepToGrassmannian`,
  `PartialFlag.twoStepToProjectivization`, `specialGrassSchubertVariety`,
  `specialGrassSchubertVariety_eq_image_preimage`, `stdSchubertVariety_pieriCycle_eq_preimage`,
  `projectedRichardsonGrass`, `projectedRichardsonProj`, `mem_projectedRichardsonProj_iff`:
  forgetful correspondence, Pieri pullback using `Equiv.Perm.pieriCycle`, and projections.
-/

@[expose] public section

open TauCeti

namespace Module

/-! ### Standard opposite complete flag -/

section OppositeFlag

variable {K : Type*} [DivisionRing K] {n : ℕ}

variable (K n) in
/-- The **standard opposite complete flag** $E'_\bullet \in \mathrm{Fl}_n(K^n)$, spanned by the
reversed standard coordinate basis $(e_{n-1}, \dots, e_0)$. -/
noncomputable def stdOppositeFlag : CompleteFlag K n (Fin n → K) :=
  CompleteFlag.ofBasis ((Pi.basisFun K (Fin n)).reindex Fin.revPerm)

variable (K n) in
theorem stdOppositeFlag_def :
    stdOppositeFlag K n = CompleteFlag.ofBasis ((Pi.basisFun K (Fin n)).reindex Fin.revPerm) := rfl

variable (K n) in
@[simp, grind =]
theorem stdOppositeFlag_subspace (i : Fin (n + 1)) :
    (stdOppositeFlag K n).subspace i = ((Pi.basisFun K (Fin n)).reindex Fin.revPerm).flag i := rfl

/-- A vector $v \in K^n$ lies in $E'_i$ iff $v_j = 0$ whenever $i \le \mathrm{rev}(j)$. -/
theorem mem_stdOppositeFlag_subspace_iff {i : Fin (n + 1)} {v : Fin n → K} :
    v ∈ (stdOppositeFlag K n).subspace i ↔ ∀ j : Fin n, i.val ≤ (Fin.rev j).val → v j = 0 := by
  rw [stdOppositeFlag_subspace, Module.Basis.mem_flag_iff_repr_eq_zero]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · simpa [Module.Basis.repr_reindex_apply, Fin.revPerm_symm] using
      h (Fin.rev j) (Fin.le_def.mpr (by simpa [Fin.val_castSucc] using hj))
  · simpa [Module.Basis.repr_reindex_apply, Fin.revPerm_symm] using
      h (Fin.rev j) (by simpa [Fin.le_def, Fin.val_castSucc] using hj)

variable (K n) in
/-- `Module.stdOppositeFlag` is the pushforward of `Module.stdCompleteFlag` along coordinate
reversal `LinearEquiv.funCongrLeft K K Fin.revPerm`. -/
theorem stdOppositeFlag_eq_mapEquiv :
    stdOppositeFlag K n =
      CompleteFlag.mapEquiv (LinearEquiv.funCongrLeft K K Fin.revPerm) (stdCompleteFlag K n) := by
  ext i v; rw [mem_stdOppositeFlag_subspace_iff, CompleteFlag.mapEquiv_subspace,
    Submodule.mem_map_equiv, mem_stdCompleteFlag_subspace_iff]
  change (∀ j : Fin n, i.val ≤ (Fin.rev j).val → v j = 0) ↔
    ∀ j : Fin n, i ≤ j.castSucc → v (Fin.rev j) = 0
  exact ⟨fun h j hj ↦ h (Fin.rev j) (by simpa [Fin.le_def, Fin.val_castSucc] using hj),
    fun h j hj ↦ by simpa using h (Fin.rev j) (Fin.le_def.mpr (by simpa using hj))⟩

end OppositeFlag

namespace CompleteFlag

/-! ### Schubert varieties, opposite Schubert varieties, and Richardson varieties -/

section SchubertRichardson

variable {K : Type*} [DivisionRing K] {n : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- The **Schubert variety** $X_w(E_\bullet) \subseteq \mathrm{Fl}_n(V)$ associated to a reference
complete flag $E_\bullet \in \mathrm{Fl}_n(V)$ and $w \in \mathfrak{S}_n$. -/
def schubertVariety (E : CompleteFlag K n V) (w : Equiv.Perm (Fin n)) : Set (CompleteFlag K n V) :=
  {F | ∀ (i : Fin (n + 1)) (j : Fin n),
    (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ w k).card ≤
      Module.finrank K ↥(F.subspace i ⊓ E.subspace j.rev.succ)}

theorem schubertVariety_def (E : CompleteFlag K n V) (w : Equiv.Perm (Fin n)) :
    schubertVariety E w = {F | ∀ (i : Fin (n + 1)) (j : Fin n),
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ w k).card ≤
        Module.finrank K ↥(F.subspace i ⊓ E.subspace j.rev.succ)} := rfl

@[simp, grind =]
theorem mem_schubertVariety_iff {E F : CompleteFlag K n V} {w : Equiv.Perm (Fin n)} :
    F ∈ schubertVariety E w ↔ ∀ (i : Fin (n + 1)) (j : Fin n),
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ w k).card ≤
        Module.finrank K ↥(F.subspace i ⊓ E.subspace j.rev.succ) := Iff.rfl

variable (K) in
/-- The **standard Schubert variety** $X_w \coloneqq X_w(E_\bullet)$ in $\mathrm{Fl}_n(K^n)$. -/
noncomputable def stdSchubertVariety (w : Equiv.Perm (Fin n)) :
    Set (CompleteFlag K n (Fin n → K)) := schubertVariety (stdCompleteFlag K n) w

variable (K) in
theorem stdSchubertVariety_def (w : Equiv.Perm (Fin n)) :
    stdSchubertVariety K w = schubertVariety (stdCompleteFlag K n) w := rfl

@[simp, grind =]
theorem mem_stdSchubertVariety_iff {F : CompleteFlag K n (Fin n → K)} {w : Equiv.Perm (Fin n)} :
    F ∈ stdSchubertVariety K w ↔ F ∈ schubertVariety (stdCompleteFlag K n) w := Iff.rfl

variable (K) in
/-- The **opposite Schubert variety** $X^u \coloneqq X_{w_0 u}(E'_\bullet) \subseteq
\mathrm{Fl}_n(K^n)$. -/
noncomputable def oppSchubertVariety (u : Equiv.Perm (Fin n)) :
    Set (CompleteFlag K n (Fin n → K)) := schubertVariety (stdOppositeFlag K n) (Fin.revPerm * u)

variable (K) in
theorem oppSchubertVariety_def (u : Equiv.Perm (Fin n)) :
    oppSchubertVariety K u = schubertVariety (stdOppositeFlag K n) (Fin.revPerm * u) := rfl

@[simp, grind =]
theorem mem_oppSchubertVariety_iff {F : CompleteFlag K n (Fin n → K)} {u : Equiv.Perm (Fin n)} :
    F ∈ oppSchubertVariety K u ↔
      F ∈ schubertVariety (stdOppositeFlag K n) (Fin.revPerm * u) := Iff.rfl

variable (K) in
/-- The **Richardson variety** $X_w^u \coloneqq X_w \cap X^u \subseteq \mathrm{Fl}_n(K^n)$. -/
noncomputable def richardsonVariety (w u : Equiv.Perm (Fin n)) :
    Set (CompleteFlag K n (Fin n → K)) := stdSchubertVariety K w ∩ oppSchubertVariety K u

variable (K) in
theorem richardsonVariety_def (w u : Equiv.Perm (Fin n)) :
    richardsonVariety K w u = stdSchubertVariety K w ∩ oppSchubertVariety K u := rfl

@[simp, grind =]
theorem mem_richardsonVariety_iff {F : CompleteFlag K n (Fin n → K)} {w u : Equiv.Perm (Fin n)} :
    F ∈ richardsonVariety K w u ↔ F ∈ stdSchubertVariety K w ∧ F ∈ oppSchubertVariety K u := Iff.rfl

/-- Upper-threshold characterization of `oppSchubertVariety K u`: $F_\bullet \in X^u$ iff
$|\{k < i \mid u(k) \le j\}| \le \dim_K(F_i \cap E'_{j+1})$ for all $i, j$. -/
theorem mem_oppSchubertVariety_iff_le {F : CompleteFlag K n (Fin n → K)}
    {u : Equiv.Perm (Fin n)} :
    F ∈ oppSchubertVariety K u ↔ ∀ (i : Fin (n + 1)) (j : Fin n),
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ u k ≤ j).card ≤
        Module.finrank K ↥(F.subspace i ⊓ (stdOppositeFlag K n).subspace j.succ) := by
  rw [mem_oppSchubertVariety_iff, mem_schubertVariety_iff]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · have h' := h i j.rev; rw [Fin.rev_rev] at h'
    simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_le_rev] using h'
  · simpa only [Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.le_rev_iff] using h i j.rev

/-- Linear equivalences preserve Schubert varieties. -/
theorem mapEquiv_mem_schubertVariety_iff {W : Type*} [AddCommGroup W] [Module K W]
    (e : V ≃ₗ[K] W) (E F : CompleteFlag K n V) (w : Equiv.Perm (Fin n)) :
    mapEquiv e F ∈ schubertVariety (mapEquiv e E) w ↔ F ∈ schubertVariety E w :=
  forall₂_congr fun i j ↦ by
    rw [show (mapEquiv e F).subspace i ⊓ (mapEquiv e E).subspace j.rev.succ =
        (F.subspace i ⊓ E.subspace j.rev.succ).map e.toLinearMap from
      (Submodule.map_inf e.toLinearMap e.injective).symm, e.finrank_map_eq]

private theorem rank_le_finrank_inf_of_subspace (E F : CompleteFlag K n V)
    (i : Fin (n + 1)) (j : Fin n) :
    i.val - j.val ≤ Module.finrank K ↥(F.subspace i ⊓ E.subspace j.rev.succ) := by
  have := F.finiteDimensional_ambient
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (F.subspace i) (E.subspace j.rev.succ)
  have hle : Module.finrank K ↥(F.subspace i ⊔ E.subspace j.rev.succ) ≤ n :=
    (Submodule.finrank_le _).trans_eq F.finrank_ambient
  rw [F.finrank_subspace, E.finrank_subspace, Fin.val_succ, Fin.val_rev] at hsum
  have := j.isLt; omega

private theorem card_filter_lt_and_ge (i : Fin (n + 1)) (j : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ k).card = i.val - j.val := by
  by_cases hij : j.val ≤ i.val
  · have hc := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun k : Fin n ↦ k.val < i.val) (p := fun k : Fin n ↦ j ≤ k)
    rw [Finset.filter_filter, Finset.filter_filter,
      show (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ ¬ j ≤ k) =
        Finset.univ.filter fun k : Fin n ↦ k.val < j.val from Finset.filter_congr fun k _ ↦ by
          simp only [not_le, Fin.lt_def]; exact ⟨And.right, fun hk ↦ ⟨lt_of_lt_of_le hk hij, hk⟩⟩,
      Fin.card_filter_val_lt, Fin.card_filter_val_lt,
      Nat.min_eq_right (Nat.le_of_lt_succ i.isLt), Nat.min_eq_right j.isLt.le] at hc; omega
  · rw [Finset.filter_eq_empty_iff.mpr fun k _ ⟨_, h2⟩ ↦ by
      have : j.val ≤ k.val := h2; omega, Finset.card_empty]; omega

/-- The Schubert variety of the identity $1 \in \mathfrak{S}_n$ is $\mathrm{Fl}_n(V)$. -/
@[simp]
theorem schubertVariety_one (E : CompleteFlag K n V) : schubertVariety E 1 = Set.univ := by
  ext F; simp only [Set.mem_univ, iff_true, mem_schubertVariety_iff]; intro i j
  rw [show (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ (1 : Equiv.Perm (Fin n)) k) =
      Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ k from
    Finset.filter_congr fun k _ ↦ by simp, card_filter_lt_and_ge]
  exact rank_le_finrank_inf_of_subspace E F i j

/-- The Schubert variety of the longest element `Fin.revPerm` is the singleton $\{E_\bullet\}$. -/
@[simp]
theorem schubertVariety_revPerm (E : CompleteFlag K n V) :
    schubertVariety E Fin.revPerm = {E} := by
  ext F; simp only [Set.mem_singleton_iff, mem_schubertVariety_iff]
  refine ⟨fun h ↦ ?_, fun hFE i j ↦ ?_⟩
  · ext i : 2; rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · rw [show i = 0 from Fin.ext hi0, F.subspace_zero, E.subspace_zero]
    · let j : Fin n := ⟨n - i.val, by have := i.isLt; omega⟩; have hle := h i j
      rw [show (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ Fin.revPerm k) =
            Finset.univ.filter fun k : Fin n ↦ k.val < i.val from Finset.filter_congr fun k _ ↦ by
          simp only [Fin.revPerm_apply, Fin.le_def, Fin.val_rev, j]
          exact ⟨And.left, fun hk ↦ ⟨hk, by have := k.isLt; have := i.isLt; omega⟩⟩,
        Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ i.isLt),
        show j.rev.succ = i from Fin.ext (by simp [j]; have := i.isLt; omega)] at hle
      have hfin : Module.finrank K ↥(F.subspace i ⊓ E.subspace i) = i.val :=
        le_antisymm ((Submodule.finrank_mono inf_le_left).trans_eq (F.finrank_subspace i)) hle
      exact (Submodule.eq_of_le_of_finrank_eq inf_le_left
        (hfin.trans (F.finrank_subspace i).symm)).symm.trans
        (Submodule.eq_of_le_of_finrank_eq inf_le_right (hfin.trans (E.finrank_subspace i).symm))
  · subst hFE; rcases le_total i j.rev.succ with hij | hij
    · rw [inf_eq_left.mpr (F.mono hij), F.finrank_subspace]
      exact (Finset.card_le_card (t := Finset.univ.filter fun k : Fin n ↦ k.val < i.val) fun k hk ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩).trans
        (by rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ i.isLt)])
    · rw [inf_eq_right.mpr (F.mono hij), F.finrank_subspace]
      exact (Finset.card_le_card (t := Finset.univ.filter fun k : Fin n ↦ k.val < j.rev.succ.val)
        fun k hk ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.revPerm_apply, Fin.le_def,
            Fin.val_rev, Fin.val_succ] at hk ⊢; have := k.isLt; have := j.isLt; omega).trans
        (by rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ j.rev.succ.isLt)])

private theorem forall_fin_succ_le_iff_fin_lt {P Q : Fin n → Prop} [DecidablePred P]
    [DecidablePred Q] :
    (∀ i : Fin (n + 1), (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ P k).card ≤
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ Q k).card) ↔
    (∀ a : Fin n, (Finset.univ.filter fun k : Fin n ↦ k ≤ a ∧ P k).card ≤
      (Finset.univ.filter fun k : Fin n ↦ k ≤ a ∧ Q k).card) := by
  have hfilt : ∀ (a : Fin n) (R : Fin n → Prop) [DecidablePred R],
      (Finset.univ.filter fun k : Fin n ↦ k.val < a.succ.val ∧ R k) =
        Finset.univ.filter fun k : Fin n ↦ k ≤ a ∧ R k := fun a R _ ↦
    Finset.filter_congr fun k _ ↦ and_congr_left fun _ ↦ by
      simp only [Fin.val_succ, Fin.le_def]; omega
  refine ⟨fun h a ↦ by simpa only [hfilt a P, hfilt a Q] using h a.succ, fun h i ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
  · have hemp : (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ P k) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun k _ hk ↦ by omega
    rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  · let a : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    rw [show i = a.succ from Fin.ext (by simp [a]; omega), hfilt a P, hfilt a Q]; exact h a

/-- **Bruhat antitonicity of Schubert varieties**: $w \le u \implies X_u(E_\bullet) \subseteq
X_w(E_\bullet)$. -/
theorem schubertVariety_anti (E : CompleteFlag K n V) {w u : Equiv.Perm (Fin n)}
    (hwu : (permCoxeterSystem n).BruhatLE w u) : schubertVariety E u ⊆ schubertVariety E w := by
  have hrank := (Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le w u).mp hwu
  exact fun F hF i j ↦ le_trans (forall_fin_succ_le_iff_fin_lt.mpr (fun a ↦ hrank a j) i) (hF i j)

variable (K) in
/-- The **coordinate complete flag** $F^{(v)}_\bullet \in \mathrm{Fl}_n(K^n)$ of
$v \in \mathfrak{S}_n$, whose $i$-th subspace is $\mathrm{span}_K\{e_{\mathrm{rev}(v(k))} \mid
k < i\}$. -/
noncomputable def coordFlag (v : Equiv.Perm (Fin n)) : CompleteFlag K n (Fin n → K) :=
  CompleteFlag.ofBasis ((Pi.basisFun K (Fin n)).reindex (Fin.revPerm * v)⁻¹)

variable (K) in
theorem coordFlag_def (v : Equiv.Perm (Fin n)) :
    coordFlag K v = CompleteFlag.ofBasis ((Pi.basisFun K (Fin n)).reindex (Fin.revPerm * v)⁻¹) :=
  rfl

/-- Coordinate characterization of `(coordFlag K v).subspace i`. -/
theorem mem_coordFlag_subspace_iff {v : Equiv.Perm (Fin n)} {i : Fin (n + 1)} {x : Fin n → K} :
    x ∈ (coordFlag K v).subspace i ↔ ∀ k : Fin n, i.val ≤ k.val → x (Fin.rev (v k)) = 0 := by
  rw [coordFlag_def, ofBasis_subspace, Module.Basis.mem_flag_iff_repr_eq_zero]
  simp only [Module.Basis.repr_reindex_apply, Pi.basisFun_repr, Fin.le_def, Fin.val_castSucc]; rfl

variable (K n) in
@[simp]
theorem coordFlag_revPerm :
    coordFlag K (Fin.revPerm : Equiv.Perm (Fin n)) = stdCompleteFlag K n := by
  ext i x; rw [mem_coordFlag_subspace_iff, mem_stdCompleteFlag_subspace_iff]
  simp [Fin.le_def, Fin.val_castSucc]

variable (K n) in
@[simp]
theorem coordFlag_one : coordFlag K (1 : Equiv.Perm (Fin n)) = stdOppositeFlag K n := by
  ext i x; rw [mem_coordFlag_subspace_iff, mem_stdOppositeFlag_subspace_iff]
  exact ⟨fun h j hj ↦ by simpa using h (Fin.rev j) hj,
    fun h k hk ↦ by simpa using h (Fin.rev k) (by simpa using hk)⟩

variable (K) in
/-- The **coordinate subspace** $\mathrm{span}_K\{e_q \mid q \in S\} \le K^n$, characterized by
vanishing on coordinates outside $S$. -/
def coordSubspace (S : Finset (Fin n)) : Submodule K (Fin n → K) where
  carrier := {v | ∀ q : Fin n, q ∉ S → v q = 0}
  add_mem' ha hb q hq := by simp [ha q hq, hb q hq]
  zero_mem' _ _ := rfl
  smul_mem' _ _ ha q hq := by simp [ha q hq]

variable (K) in
theorem coordSubspace_def (S : Finset (Fin n)) :
    (coordSubspace K S : Set (Fin n → K)) = {v | ∀ q : Fin n, q ∉ S → v q = 0} := rfl

@[simp, grind =]
theorem mem_coordSubspace_iff {S : Finset (Fin n)} {v : Fin n → K} :
    v ∈ coordSubspace K S ↔ ∀ q : Fin n, q ∉ S → v q = 0 := Iff.rfl

theorem coordSubspace_mono {S T : Finset (Fin n)} (h : S ⊆ T) :
    coordSubspace K S ≤ coordSubspace K T :=
  fun _ hv q hq ↦ hv q fun hS ↦ hq (h hS)

theorem coordSubspace_inf (S T : Finset (Fin n)) :
    coordSubspace K S ⊓ coordSubspace K T = coordSubspace K (S ∩ T) := by
  ext v; simp only [Submodule.mem_inf, mem_coordSubspace_iff, Finset.mem_inter, not_and_or]
  exact ⟨fun ⟨h1, h2⟩ q hq ↦ hq.elim (h1 q) (h2 q),
    fun h ↦ ⟨fun q hq ↦ h q (Or.inl hq), fun q hq ↦ h q (Or.inr hq)⟩⟩

theorem coordSubspace_sup (S T : Finset (Fin n)) :
    coordSubspace K S ⊔ coordSubspace K T = coordSubspace K (S ∪ T) := by
  refine le_antisymm (sup_le (coordSubspace_mono Finset.subset_union_left)
    (coordSubspace_mono Finset.subset_union_right)) fun v hv ↦ ?_
  rw [show v = (fun q ↦ if q ∈ S then v q else 0) + (fun q ↦ if q ∈ T \ S then v q else 0) from by
    ext q; by_cases hS : q ∈ S <;> by_cases hT : q ∈ T <;>
      simp [hS, hT, fun h : q ∉ S ∪ T ↦ hv q h]]
  exact Submodule.add_mem_sup (fun q hq ↦ by simp [hq]) (fun q hq ↦ by simp [hq])

@[simp]
theorem coordSubspace_bot : coordSubspace K (∅ : Finset (Fin n)) = ⊥ := by
  ext v; simp [mem_coordSubspace_iff, funext_iff]

@[simp]
theorem coordSubspace_top : coordSubspace K (Finset.univ : Finset (Fin n)) = ⊤ := by
  ext v; simp [mem_coordSubspace_iff]

theorem coordSubspace_eq_span (S : Finset (Fin n)) :
    coordSubspace K S =
      Submodule.span K (Set.range fun q : S ↦ (Pi.single q.val (1 : K) : Fin n → K)) := by
  ext v; refine ⟨fun hv ↦ ?_, fun hv q hq ↦ (Submodule.span_le.mpr (by
    rintro _ ⟨r, rfl⟩
    exact Pi.single_eq_of_ne (show q ≠ r.val from fun h ↦ hq (h ▸ r.property)) 1) :
    Submodule.span K _ ≤ LinearMap.ker (LinearMap.proj (R := K) q)) hv⟩
  rw [show v = ∑ q : S, v q.val • (Pi.single q.val (1 : K) : Fin n → K) from by
    ext r; rw [Finset.sum_apply]; by_cases hr : r ∈ S
    · rw [Finset.sum_eq_single ⟨r, hr⟩ (fun b _ hb ↦ by
        simp [Pi.single_eq_of_ne (fun h : r = b.val ↦ hb (Subtype.ext h.symm))])
        (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
    · rw [hv r hr]; symm; exact Finset.sum_eq_zero fun b _ ↦ by
        simp [Pi.single_eq_of_ne (show r ≠ b.val from fun h ↦ hr (h ▸ b.property))]]
  exact Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self q))

@[simp]
theorem finrank_coordSubspace (S : Finset (Fin n)) :
    Module.finrank K (coordSubspace K S) = S.card := by
  rw [coordSubspace_eq_span]
  have hli : LinearIndependent K (fun q : S ↦ (Pi.single q.val (1 : K) : Fin n → K)) := by
    convert (Pi.basisFun K (Fin n)).linearIndependent.comp (Subtype.val : S → Fin n)
      Subtype.val_injective using 1
    ext q r; simp [Pi.basisFun_apply]
  rw [finrank_span_eq_card hli, Fintype.card_coe]

private theorem stdCompleteFlag_subspace_eq_coordSubspace (i : Fin (n + 1)) :
    (stdCompleteFlag K n).subspace i =
      coordSubspace K (Finset.univ.filter fun q : Fin n ↦ q.val < i.val) := by
  ext v; rw [mem_stdCompleteFlag_subspace_iff]
  simp [mem_coordSubspace_iff, Fin.le_def, Fin.val_castSucc]

private theorem stdOppositeFlag_subspace_eq_coordSubspace (i : Fin (n + 1)) :
    (stdOppositeFlag K n).subspace i =
      coordSubspace K (Finset.univ.filter fun q : Fin n ↦ (Fin.rev q).val < i.val) := by
  ext v; rw [mem_stdOppositeFlag_subspace_iff]; simp [mem_coordSubspace_iff]

private theorem finrank_coordFlag_inf_coordSubspace (v : Equiv.Perm (Fin n)) (i : Fin (n + 1))
    (S : Finset (Fin n)) :
    Module.finrank K ↥((coordFlag K v).subspace i ⊓ coordSubspace K S) =
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ Fin.rev (v k) ∈ S).card := by
  have hcf : (coordFlag K v).subspace i = coordSubspace K
      ((Finset.univ.filter fun k : Fin n ↦ k.val < i.val).image fun k ↦ Fin.rev (v k)) := by
    ext x; rw [mem_coordFlag_subspace_iff, mem_coordSubspace_iff]
    refine ⟨fun h q hq ↦ ?_, fun h k hk ↦ h _ fun hmem ↦ ?_⟩
    · let k : Fin n := v⁻¹ (Fin.rev q); have hqk : Fin.rev (v k) = q := by simp [k]
      by_cases hki : i.val ≤ k.val
      · simpa [hqk] using h k hki
      · have hmem : q ∈ (Finset.univ.filter fun k : Fin n ↦ k.val < i.val).image
            fun k ↦ Fin.rev (v k) :=
          Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_le.mp hki⟩, hqk⟩
        exact absurd hmem hq
    · obtain ⟨k', hk', heq⟩ := Finset.mem_image.mp hmem
      have : k' = k := v.injective (Fin.rev_injective heq); subst this
      have := (Finset.mem_filter.mp hk').2; omega
  rw [hcf, coordSubspace_inf, finrank_coordSubspace, ← Finset.card_image_of_injective
    (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ Fin.rev (v k) ∈ S)
    (Fin.rev_injective.comp v.injective)]
  congr 1; ext q; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and, Function.comp_apply]
  exact ⟨fun ⟨⟨k, hki, hkq⟩, hq⟩ ↦ ⟨k, ⟨hki, hkq ▸ hq⟩, hkq⟩,
    fun ⟨k, ⟨hki, hkS⟩, hkq⟩ ↦ ⟨⟨k, hki, hkq⟩, hkq ▸ hkS⟩⟩

/-- Exact intersection dimension of a coordinate flag with `stdCompleteFlag K n`. -/
theorem finrank_coordFlag_inf_stdCompleteFlag (v : Equiv.Perm (Fin n)) (i : Fin (n + 1))
    (j : Fin n) :
    Module.finrank K ↥((coordFlag K v).subspace i ⊓ (stdCompleteFlag K n).subspace j.rev.succ) =
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ v k).card := by
  rw [stdCompleteFlag_subspace_eq_coordSubspace, finrank_coordFlag_inf_coordSubspace]
  congr 1; exact Finset.filter_congr fun k _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ, Fin.val_rev, Fin.le_def]
    have := j.isLt; have := (v k).isLt; omega

/-- Exact intersection dimension of a coordinate flag with `stdOppositeFlag K n`. -/
theorem finrank_coordFlag_inf_stdOppositeFlag (v : Equiv.Perm (Fin n)) (i : Fin (n + 1))
    (j : Fin n) :
    Module.finrank K ↥((coordFlag K v).subspace i ⊓ (stdOppositeFlag K n).subspace j.succ) =
      (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ v k ≤ j).card := by
  rw [stdOppositeFlag_subspace_eq_coordSubspace, finrank_coordFlag_inf_coordSubspace]
  congr 1; exact Finset.filter_congr fun k _ ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_rev, Fin.val_succ, Fin.le_def]
    omega

/-- `coordFlag K v ∈ stdSchubertVariety K w ↔ BruhatLE w v`. -/
theorem coordFlag_mem_stdSchubertVariety_iff {w v : Equiv.Perm (Fin n)} :
    coordFlag K v ∈ stdSchubertVariety K w ↔ (permCoxeterSystem n).BruhatLE w v := by
  rw [mem_stdSchubertVariety_iff, mem_schubertVariety_iff,
    Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le]
  simp_rw [finrank_coordFlag_inf_stdCompleteFlag]
  exact forall_comm.trans ((forall_congr' fun _ ↦ forall_fin_succ_le_iff_fin_lt).trans forall_comm)

/-- `coordFlag K v ∈ oppSchubertVariety K u ↔ BruhatLE v u`. -/
theorem coordFlag_mem_oppSchubertVariety_iff {u v : Equiv.Perm (Fin n)} :
    coordFlag K v ∈ oppSchubertVariety K u ↔ (permCoxeterSystem n).BruhatLE v u := by
  rw [mem_oppSchubertVariety_iff_le, Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_ge]
  simp_rw [finrank_coordFlag_inf_stdOppositeFlag]
  exact forall_comm.trans ((forall_congr' fun _ ↦ forall_fin_succ_le_iff_fin_lt).trans forall_comm)

/-- `coordFlag K v ∈ richardsonVariety K w u ↔ BruhatLE w v ∧ BruhatLE v u`. -/
theorem coordFlag_mem_richardsonVariety_iff {w u v : Equiv.Perm (Fin n)} :
    coordFlag K v ∈ richardsonVariety K w u ↔
      (permCoxeterSystem n).BruhatLE w v ∧ (permCoxeterSystem n).BruhatLE v u := by
  rw [mem_richardsonVariety_iff, coordFlag_mem_stdSchubertVariety_iff,
    coordFlag_mem_oppSchubertVariety_iff]

/-- Opposite standard subspaces of complementary dimensions are disjoint:
$E_{n - j} \cap E'_j = \{0\}$. -/
theorem stdCompleteFlag_inf_stdOppositeFlag_eq_bot (j : Fin (n + 1)) :
    (stdCompleteFlag K n).subspace j.rev ⊓ (stdOppositeFlag K n).subspace j = ⊥ := by
  rw [stdCompleteFlag_subspace_eq_coordSubspace, stdOppositeFlag_subspace_eq_coordSubspace,
    coordSubspace_inf, ← coordSubspace_bot]
  congr 1; ext q; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and, Fin.val_rev]
  intro _; have := q.isLt; have := j.isLt; omega

/-- Upper-threshold rank count $|\{k < i \mid \sigma(k) \ge x\}|$ for
$\sigma \in \mathfrak{S}_n$. -/
def countGE (σ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) (x : ℕ) : ℕ :=
  (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x ≤ (σ k).val).card

theorem countGE_def (σ : Equiv.Perm (Fin n)) (i : Fin (n + 1)) (x : ℕ) :
    countGE σ i x = (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x ≤ (σ k).val).card :=
  rfl

private theorem countGE_le_finrank_std {F : CompleteFlag K n (Fin n → K)}
    {w : Equiv.Perm (Fin n)} (hFw : F ∈ stdSchubertVariety K w)
    (i : Fin (n + 1)) {x : ℕ} (hx : x ≤ n) :
    countGE w i x ≤
      Module.finrank K ↥(F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x, by omega⟩) := by
  by_cases hxn : x < n
  · let j : Fin n := ⟨x, hxn⟩; have h := (mem_stdSchubertVariety_iff.mp hFw) i j
    rwa [show j.rev.succ = ⟨n - x, by omega⟩ from Fin.ext (by simp [j]; omega)] at h
  · rw [countGE_def, Finset.filter_eq_empty_iff.mpr fun k _ ⟨_, hle⟩ ↦ by
      have := (w k).isLt; omega]
    simp

private theorem sub_countGE_le_finrank_opp {F : CompleteFlag K n (Fin n → K)}
    {u : Equiv.Perm (Fin n)} (hFu : F ∈ oppSchubertVariety K u)
    (i : Fin (n + 1)) {x : ℕ} (hx : x ≤ n) :
    i.val - countGE u i x ≤
      Module.finrank K ↥(F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x, by omega⟩) := by
  rcases Nat.eq_zero_or_pos x with rfl | hxpos
  · simp [countGE_def, Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ i.isLt)]
  · let j : Fin n := ⟨x - 1, by omega⟩; have h := (mem_oppSchubertVariety_iff_le.mp hFu) i j
    rw [show j.succ = ⟨x, by omega⟩ from Fin.ext (by simp [j]; omega)] at h
    have hc := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun k : Fin n ↦ k.val < i.val) (p := fun k : Fin n ↦ x ≤ (u k).val)
    rw [Finset.filter_filter, Finset.filter_filter, Fin.card_filter_val_lt,
      Nat.min_eq_right (Nat.le_of_lt_succ i.isLt),
      show (Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ ¬ x ≤ (u k).val) =
        Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ u k ≤ j from
      Finset.filter_congr fun k _ ↦ by simp only [not_le, Fin.le_def, j]; omega] at hc
    rw [countGE_def]; omega

/-- Rank-cut inequality and direct-sum splitting criterion for $F_\bullet \in X_w^u$ at a
threshold $x \le n$. -/
theorem richardson_cut_bounds {F : CompleteFlag K n (Fin n → K)}
    {w u : Equiv.Perm (Fin n)} (hF : F ∈ richardsonVariety K w u)
    (i : Fin (n + 1)) {x : ℕ} (hx : x ≤ n) :
    countGE w i x ≤ countGE u i x ∧ (countGE w i x = countGE u i x →
      (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x, by omega⟩) ⊔
        (F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x, by omega⟩) = F.subspace i ∧
      Module.finrank K ↥(F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x, by omega⟩) =
        countGE w i x) := by
  have hA := countGE_le_finrank_std hF.1 i hx; have hB := sub_countGE_le_finrank_opp hF.2 i hx
  have hrev : (⟨x, by omega⟩ : Fin (n + 1)).rev = ⟨n - x, by omega⟩ := Fin.ext (by simp)
  have hdisj : (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x, by omega⟩) ⊓
      (F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x, by omega⟩) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have : v ∈ (stdCompleteFlag K n).subspace (⟨x, by omega⟩ : Fin (n + 1)).rev ⊓
        (stdOppositeFlag K n).subspace ⟨x, by omega⟩ := ⟨hrev.symm ▸ hv.1.2, hv.2.2⟩
    rwa [stdCompleteFlag_inf_stdOppositeFlag_eq_bot ⟨x, by omega⟩] at this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x, by omega⟩)
    (F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x, by omega⟩)
  rw [hdisj, finrank_bot, add_zero] at hsum
  have hle : (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x, by omega⟩) ⊔
      (F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x, by omega⟩) ≤ F.subspace i :=
    sup_le inf_le_left inf_le_left
  have hup := (Submodule.finrank_mono hle).trans_eq (F.finrank_subspace i)
  have hcu : countGE u i x ≤ i.val :=
    (Finset.card_le_card (t := Finset.univ.filter fun k : Fin n ↦ k.val < i.val) fun k hk ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩).trans
      (by rw [Fin.card_filter_val_lt, Nat.min_eq_right (Nat.le_of_lt_succ i.isLt)])
  exact ⟨by omega, fun heq ↦
    ⟨Submodule.eq_of_le_of_finrank_eq hle (by rw [F.finrank_subspace]; omega), by omega⟩⟩

/-- Interval direct-sum splitting of $F_i$ along a value window $[x_1, x_2)$ when the upper-rank
counts of $w$ and $u$ agree at both endpoints. -/
theorem subspace_splits_interval {F : CompleteFlag K n (Fin n → K)}
    {w u : Equiv.Perm (Fin n)} (hF : F ∈ richardsonVariety K w u)
    (i : Fin (n + 1)) {x₁ x₂ : ℕ} (hx : x₁ ≤ x₂) (hx₂ : x₂ ≤ n)
    (h1 : countGE w i x₁ = countGE u i x₁) (h2 : countGE w i x₂ = countGE u i x₂) :
    let W := Finset.univ.filter fun q : Fin n ↦ x₁ ≤ (Fin.rev q).val ∧ (Fin.rev q).val < x₂
    (F.subspace i ⊓ coordSubspace K W) ⊔ (F.subspace i ⊓ coordSubspace K Wᶜ) = F.subspace i ∧
    Module.finrank K ↥(F.subspace i ⊓ coordSubspace K W) =
      (Finset.univ.filter fun k : Fin n ↦
        k.val < i.val ∧ x₁ ≤ (w k).val ∧ (w k).val < x₂).card := by
  intro W
  have hW : (stdCompleteFlag K n).subspace ⟨n - x₁, by omega⟩ ⊓
      (stdOppositeFlag K n).subspace ⟨x₂, by omega⟩ = coordSubspace K W := by
    rw [stdCompleteFlag_subspace_eq_coordSubspace, stdOppositeFlag_subspace_eq_coordSubspace,
      coordSubspace_inf]; congr 1; ext q
    simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and, W, Fin.val_rev]
    have := q.isLt; omega
  have hWc : (stdCompleteFlag K n).subspace ⟨n - x₂, by omega⟩ ⊔
      (stdOppositeFlag K n).subspace ⟨x₁, by omega⟩ = coordSubspace K Wᶜ := by
    rw [stdCompleteFlag_subspace_eq_coordSubspace, stdOppositeFlag_subspace_eq_coordSubspace,
      coordSubspace_sup]; congr 1; ext q
    simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, W,
      Fin.val_rev, not_and, not_lt]; have := q.isLt; omega
  have ⟨hs1, hf1⟩ := (richardson_cut_bounds hF i (by omega)).2 h1
  have ⟨hs2, hf2⟩ := (richardson_cut_bounds hF i hx₂).2 h2
  have hmono_E : (⟨n - x₂, by omega⟩ : Fin (n + 1)) ≤ ⟨n - x₁, by omega⟩ :=
    Fin.mk_le_mk.mpr (by omega)
  have hmod : F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x₁, by omega⟩ =
      (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x₂, by omega⟩) ⊔
      (F.subspace i ⊓ coordSubspace K W) := by
    have ha := sup_inf_assoc_of_le (F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x₂, by omega⟩)
      (inf_le_inf_left (F.subspace i) ((stdCompleteFlag K n).mono hmono_E))
    rwa [hs2, inf_eq_right.mpr inf_le_left,
      show (F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x₂, by omega⟩) ⊓
        (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x₁, by omega⟩) =
        F.subspace i ⊓ coordSubspace K W from by rw [← hW]; ac_rfl] at ha
  have hsplit : (F.subspace i ⊓ coordSubspace K W) ⊔ (F.subspace i ⊓ coordSubspace K Wᶜ) =
      F.subspace i := le_antisymm (sup_le inf_le_left inf_le_left) (by
    calc F.subspace i
        = (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x₁, by omega⟩) ⊔
            (F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x₁, by omega⟩) := hs1.symm
      _ = ((F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x₂, by omega⟩) ⊔
            (F.subspace i ⊓ coordSubspace K W)) ⊔
            (F.subspace i ⊓ (stdOppositeFlag K n).subspace ⟨x₁, by omega⟩) := by rw [hmod]
      _ ≤ (F.subspace i ⊓ coordSubspace K W) ⊔ (F.subspace i ⊓ coordSubspace K Wᶜ) :=
        sup_le (sup_le (le_sup_of_le_right (inf_le_inf_left _ (hWc ▸ le_sup_left))) le_sup_left)
          (le_sup_of_le_right (inf_le_inf_left _ (hWc ▸ le_sup_right))))
  have hdisj : (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x₂, by omega⟩) ⊓
      (F.subspace i ⊓ coordSubspace K W) = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv
    have hrev : (⟨x₂, by omega⟩ : Fin (n + 1)).rev = ⟨n - x₂, by omega⟩ := Fin.ext (by simp)
    have : v ∈ (stdCompleteFlag K n).subspace (⟨x₂, by omega⟩ : Fin (n + 1)).rev ⊓
        (stdOppositeFlag K n).subspace ⟨x₂, by omega⟩ := ⟨hrev.symm ▸ hv.1.2, (hW ▸ hv.2.2).2⟩
    rwa [stdCompleteFlag_inf_stdOppositeFlag_eq_bot ⟨x₂, by omega⟩] at this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (F.subspace i ⊓ (stdCompleteFlag K n).subspace ⟨n - x₂, by omega⟩)
    (F.subspace i ⊓ coordSubspace K W)
  rw [← hmod, hdisj, finrank_bot, add_zero] at hsum
  have hc := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x₁ ≤ (w k).val)
    (p := fun k : Fin n ↦ x₂ ≤ (w k).val)
  rw [Finset.filter_filter, Finset.filter_filter,
    show (Finset.univ.filter fun k : Fin n ↦ (k.val < i.val ∧ x₁ ≤ (w k).val) ∧ x₂ ≤ (w k).val) =
      Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x₂ ≤ (w k).val from
    Finset.filter_congr fun k _ ↦ by omega,
    show (Finset.univ.filter fun k : Fin n ↦ (k.val < i.val ∧ x₁ ≤ (w k).val) ∧ ¬ x₂ ≤ (w k).val) =
      Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ x₁ ≤ (w k).val ∧ (w k).val < x₂ from
    Finset.filter_congr fun k _ ↦ by simp only [not_le]; tauto] at hc
  rw [countGE_def] at hf1 hf2; exact ⟨hsplit, by omega⟩

/-- **Nonemptiness of Richardson varieties**: $(X_w^u).\mathrm{Nonempty} \iff w \le u$. -/
theorem richardsonVariety_nonempty_iff {w u : Equiv.Perm (Fin n)} :
    (richardsonVariety K w u).Nonempty ↔ (permCoxeterSystem n).BruhatLE w u := by
  refine ⟨fun ⟨F, hF⟩ ↦ ?_, fun hwu ↦ ⟨coordFlag K w,
    coordFlag_mem_richardsonVariety_iff.mpr ⟨(permCoxeterSystem n).bruhatLE_refl w, hwu⟩⟩⟩
  rw [Equiv.Perm.bruhatLE_permCoxeterSystem_iff_rank_le]; intro a b
  have hfilt : ∀ σ : Equiv.Perm (Fin n),
      (Finset.univ.filter fun k : Fin n ↦ k.val < a.succ.val ∧ b.val ≤ (σ k).val) =
        Finset.univ.filter fun k : Fin n ↦ k ≤ a ∧ b ≤ σ k := fun σ ↦
    Finset.filter_congr fun k _ ↦ and_congr_left fun _ ↦ by
      simp only [Fin.val_succ, Fin.le_def]; omega
  simpa only [countGE_def, hfilt] using (richardson_cut_bounds hF a.succ b.isLt.le).1

end SchubertRichardson

/-! ### Two-step flag forgetful correspondence and special Grassmannian Schubert varieties -/

section Correspondence

variable {K : Type*} [DivisionRing K] {n m : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

private def mkTwoStepFlag [FiniteDimensional K V] {L U : Submodule K V} (hLU : L ≤ U)
    (hL : Module.finrank K L = 1) (hU : Module.finrank K U = m) : PartialFlag K ![1, m] V where
  subspace := ![L, U]
  finiteDimensional := inferInstance
  mono i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact le_rfl | exact hLU | contradiction
  finrank_subspace j := by fin_cases j <;> assumption

/-- Forgetful projection $\varphi : \mathrm{Fl}_n(V) \to \mathrm{Gr}_K(m, V)$, sending
$F_\bullet \mapsto F_m$. -/
def toGrassmannian (hm : m ≤ n) (F : CompleteFlag K n V) : _root_.Grassmannian K m V :=
  ⟨F.subspace ⟨m, Nat.lt_succ_of_le hm⟩, F.instFiniteDimensionalSubspace ⟨m, Nat.lt_succ_of_le hm⟩,
    F.finrank_subspace ⟨m, Nat.lt_succ_of_le hm⟩⟩

theorem toGrassmannian_def (hm : m ≤ n) (F : CompleteFlag K n V) :
    F.toGrassmannian hm = ⟨F.subspace ⟨m, Nat.lt_succ_of_le hm⟩,
      F.instFiniteDimensionalSubspace ⟨m, Nat.lt_succ_of_le hm⟩,
      F.finrank_subspace ⟨m, Nat.lt_succ_of_le hm⟩⟩ := rfl

@[simp, grind =]
theorem toGrassmannian_submodule (hm : m ≤ n) (F : CompleteFlag K n V) :
    (F.toGrassmannian hm).submodule = F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ := rfl

/-- Forgetful projection $\mathrm{Fl}_n(V) \to \mathrm{Fl}(1, m; V)$, sending
$F_\bullet \mapsto (F_1, F_m)$. -/
def toTwoStepFlag (h1m : 1 ≤ m) (hmn : m ≤ n) (F : CompleteFlag K n V) :
    PartialFlag K ![1, m] V where
  subspace := ![F.subspace ⟨1, by omega⟩, F.subspace ⟨m, Nat.lt_succ_of_le hmn⟩]
  finiteDimensional := F.finiteDimensional_ambient
  mono i j hij := by
    fin_cases i <;> fin_cases j <;>
      first | exact le_rfl | exact F.mono (Fin.le_def.mpr h1m) | contradiction
  finrank_subspace j := by
    fin_cases j <;> [exact F.finrank_subspace ⟨1, by omega⟩; exact F.finrank_subspace _]

@[simp, grind =]
theorem toTwoStepFlag_subspace_zero (h1m : 1 ≤ m) (hmn : m ≤ n) (F : CompleteFlag K n V) :
    (F.toTwoStepFlag h1m hmn).subspace 0 = F.subspace ⟨1, by omega⟩ := rfl

@[simp, grind =]
theorem toTwoStepFlag_subspace_one (h1m : 1 ≤ m) (hmn : m ≤ n) (F : CompleteFlag K n V) :
    (F.toTwoStepFlag h1m hmn).subspace 1 = F.subspace ⟨m, Nat.lt_succ_of_le hmn⟩ := rfl

end Correspondence

end CompleteFlag

namespace PartialFlag

variable {K : Type*} [DivisionRing K] {m : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- Forgetful projection $\pi : \mathrm{Fl}(1, m; V) \to \mathrm{Gr}_K(m, V)$. -/
def twoStepToGrassmannian (P : PartialFlag K ![1, m] V) : _root_.Grassmannian K m V :=
  ⟨P.subspace 1, have := P.finiteDimensional; inferInstance, P.finrank_subspace 1⟩

theorem twoStepToGrassmannian_def (P : PartialFlag K ![1, m] V) :
    P.twoStepToGrassmannian =
      ⟨P.subspace 1, have := P.finiteDimensional; inferInstance, P.finrank_subspace 1⟩ := rfl

@[simp, grind =]
theorem twoStepToGrassmannian_submodule (P : PartialFlag K ![1, m] V) :
    P.twoStepToGrassmannian.submodule = P.subspace 1 := rfl

/-- Forgetful projection $\psi : \mathrm{Fl}(1, m; V) \to \mathbb{P}(V)$. -/
noncomputable def twoStepToProjectivization (P : PartialFlag K ![1, m] V) :
    Projectivization K V :=
  _root_.Grassmannian.equivProjectivization K V
    ⟨P.subspace 0, have := P.finiteDimensional; inferInstance, P.finrank_subspace 0⟩

theorem twoStepToProjectivization_def (P : PartialFlag K ![1, m] V) :
    P.twoStepToProjectivization = _root_.Grassmannian.equivProjectivization K V
      ⟨P.subspace 0, have := P.finiteDimensional; inferInstance, P.finrank_subspace 0⟩ := rfl

@[simp, grind =]
theorem twoStepToProjectivization_submodule (P : PartialFlag K ![1, m] V) :
    P.twoStepToProjectivization.submodule = P.subspace 0 :=
  _root_.Grassmannian.submodule_equivProjectivization
    ⟨P.subspace 0, have := P.finiteDimensional; inferInstance, P.finrank_subspace 0⟩

end PartialFlag

namespace CompleteFlag

section PieriCorrespondence

variable {K : Type*} [DivisionRing K] {n m p : ℕ} {V : Type*} [AddCommGroup V] [Module K V]

/-- Commutativity of the right triangle of the forgetful correspondence diagram. -/
@[simp]
theorem twoStepToGrassmannian_toTwoStepFlag (h1m : 1 ≤ m) (hmn : m ≤ n) (F : CompleteFlag K n V) :
    (F.toTwoStepFlag h1m hmn).twoStepToGrassmannian = F.toGrassmannian hmn :=
  _root_.Grassmannian.ext rfl

variable (K) in
/-- The **special Grassmannian Schubert variety** $Y_{(p)} \subseteq \mathrm{Gr}_K(m, K^n)$. -/
noncomputable def specialGrassSchubertVariety (n m p : ℕ) (hp : 1 ≤ p) (hmp : m + p ≤ n) :
    Set (_root_.Grassmannian K m (Fin n → K)) :=
  {U | U.submodule ⊓ (stdCompleteFlag K n).subspace ⟨n - m - p + 1, by omega⟩ ≠ ⊥}

variable (K) in
theorem specialGrassSchubertVariety_def (n m p : ℕ) (hp : 1 ≤ p) (hmp : m + p ≤ n) :
    specialGrassSchubertVariety K n m p hp hmp =
      {U | U.submodule ⊓ (stdCompleteFlag K n).subspace ⟨n - m - p + 1, by omega⟩ ≠ ⊥} := rfl

@[simp, grind =]
theorem mem_specialGrassSchubertVariety_iff {hp : 1 ≤ p} {hmp : m + p ≤ n}
    {U : _root_.Grassmannian K m (Fin n → K)} :
    U ∈ specialGrassSchubertVariety K n m p hp hmp ↔
      U.submodule ⊓ (stdCompleteFlag K n).subspace ⟨n - m - p + 1, by omega⟩ ≠ ⊥ := Iff.rfl

/-- **Correspondence identity**: $Y_{(p)} = \pi(\psi^{-1}(\mathbb{P}(E_{n+1-m-p})))$. -/
theorem specialGrassSchubertVariety_eq_image_preimage (hm : 1 ≤ m) (hp : 1 ≤ p)
    (hmp : m + p ≤ n) :
    specialGrassSchubertVariety K n m p hp hmp =
      (PartialFlag.twoStepToGrassmannian (K := K) (m := m) (V := Fin n → K)) ''
        ((PartialFlag.twoStepToProjectivization (K := K) (m := m) (V := Fin n → K)) ⁻¹'
          {L : Projectivization K (Fin n → K) |
            L.submodule ≤ (stdCompleteFlag K n).subspace ⟨n - m - p + 1, by omega⟩}) := by
  ext U; simp only [mem_specialGrassSchubertVariety_iff, Set.mem_image, Set.mem_preimage,
    Set.mem_ofPred_eq, PartialFlag.twoStepToProjectivization_submodule]
  refine ⟨fun hne ↦ ?_, fun ⟨P, hP0, hPU⟩ hbot ↦ ?_⟩
  · obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    exact ⟨mkTwoStepFlag ((Submodule.span_singleton_le_iff_mem v U.submodule).mpr hv.1)
      (finrank_span_singleton hv0) U.finrank_submodule,
      (Submodule.span_singleton_le_iff_mem v _).mpr hv.2, _root_.Grassmannian.ext rfl⟩
  · subst hPU; rw [PartialFlag.twoStepToGrassmannian_submodule] at hbot
    have h0 : P.subspace 0 = ⊥ := le_bot_iff.mp (hbot ▸ le_inf (P.mono (by decide)) hP0)
    have h1 := P.finrank_subspace 0; rw [h0, finrank_bot] at h1; simp at h1

private theorem pieriCycle_val_eq (hm : 1 ≤ m) (hmp : m + p ≤ n) (k : Fin n) :
    (Equiv.Perm.pieriCycle n m p k).val = if k.val = m - 1 then m + p - 1
      else if m ≤ k.val ∧ k.val < m + p then k.val - 1 else k.val := by
  split_ifs with h1 h2
  · have hk : k = ⟨m - 1, by omega⟩ := Fin.ext h1
    rw [hk, Equiv.Perm.pieriCycle_apply_pred hm hmp]
  · rw [Equiv.Perm.pieriCycle_apply_of_mem_Ico hm hmp h2.1 h2.2]
  · rcases lt_or_ge k.val (m - 1) with hlt | hge
    · rw [Equiv.Perm.pieriCycle_apply_of_lt hm hmp hlt]
    · rw [Equiv.Perm.pieriCycle_apply_of_ge hm hmp (by omega)]

private theorem card_pieriCycle_filter_le (hm : 1 ≤ m) (hp : 1 ≤ p) (hmp : m + p ≤ n)
    (i : Fin (n + 1)) (j : Fin n) :
    (Finset.univ.filter fun k : Fin n ↦
        k.val < i.val ∧ j ≤ Equiv.Perm.pieriCycle n m p k).card ≤
      if m ≤ i.val ∧ i.val < m + p ∧ i.val ≤ j.val ∧ j.val < m + p then 1
      else i.val - j.val := by
  set r := Equiv.Perm.pieriCycle n m p
  set S := Finset.univ.filter fun k : Fin n ↦ k.val < i.val ∧ j ≤ r k
  by_cases hwin : m ≤ i.val ∧ i.val < m + p ∧ i.val ≤ j.val ∧ j.val < m + p
  · simp only [hwin, and_self, ite_true]
    exact (Finset.card_le_card (t := {⟨m - 1, by omega⟩}) fun k hk ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk ⊢
      ext; have hrv := pieriCycle_val_eq hm hmp k; have hjk : j.val ≤ (r k).val := hk.2
      dsimp only [r] at hjk; split_ifs at hrv <;> omega).trans (by simp)
  · simp only [hwin, ite_false]; rw [← card_filter_lt_and_ge i j]
    by_cases hi_mid : m ≤ i.val ∧ i.val < m + p
    · by_cases hji : j.val < i.val
      · let f : Fin n → Fin n := fun k ↦ if k.val = m - 1 then ⟨i.val - 1, by omega⟩ else r k
        refine Finset.card_le_card_of_injOn f (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ heq ↦ ?_)
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hk ⊢
          have hrv := pieriCycle_val_eq hm hmp k; dsimp only [f]; split_ifs with hk1
          · exact ⟨by dsimp; omega, Fin.le_def.mpr (by dsimp; omega)⟩
          · exact ⟨by dsimp only [r] at hrv ⊢; split_ifs at hrv <;> omega, hk.2⟩
        · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hk₁ hk₂
          have hlt : ∀ k : Fin n, k.val < i.val → k.val ≠ m - 1 → (r k).val < i.val - 1 := by
            intro k hki hne; have hrv := pieriCycle_val_eq hm hmp k
            dsimp only [r] at hrv ⊢; split_ifs at hrv <;> omega
          dsimp only [f] at heq; split_ifs at heq with h1 h2 h2
          · exact Fin.ext (by omega)
          · have := hlt k₂ hk₂.1 h2; have := congrArg Fin.val heq; dsimp at this; omega
          · have := hlt k₁ hk₁.1 h1; have := congrArg Fin.val heq; dsimp at this; omega
          · exact r.injective heq
      · rw [show S = ∅ from Finset.filter_eq_empty_iff.mpr fun k _ ⟨hki, hjk⟩ ↦ by
          have hjk' : j.val ≤ (r k).val := hjk; have hrv := pieriCycle_val_eq hm hmp k
          dsimp only [r] at hjk'; split_ifs at hrv with hk1 hk2
          · exact hwin ⟨hi_mid.1, hi_mid.2, by omega, by omega⟩
          · omega
          · omega]
        exact Nat.zero_le _
    · refine Finset.card_le_card_of_injOn r (fun k hk ↦ ?_) (fun _ _ _ _ h ↦ r.injective h)
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_coe] at hk ⊢
      have hrv := pieriCycle_val_eq hm hmp k
      exact ⟨by dsimp only [r] at hrv ⊢; split_ifs at hrv <;> omega, hk.2⟩

/-- **Pullback identity for the Pieri cycle**: $X_{r(m, p)} = \varphi^{-1}(Y_{(p)})$. -/
theorem stdSchubertVariety_pieriCycle_eq_preimage (hm : 1 ≤ m) (hp : 1 ≤ p) (hmp : m + p ≤ n) :
    stdSchubertVariety K (Equiv.Perm.pieriCycle n m p) =
      toGrassmannian (show m ≤ n by omega) ⁻¹' specialGrassSchubertVariety K n m p hp hmp := by
  ext F; simp only [mem_stdSchubertVariety_iff, mem_schubertVariety_iff, Set.mem_preimage,
    mem_specialGrassSchubertVariety_iff, toGrassmannian_submodule]
  refine ⟨fun h hbot ↦ ?_, fun hne i j ↦ ?_⟩
  · have hle := h ⟨m, by omega⟩ ⟨m + p - 1, by omega⟩
    rw [show (⟨m + p - 1, by omega⟩ : Fin n).rev.succ = ⟨n - m - p + 1, by omega⟩ from
      Fin.ext (by simp only [Fin.val_succ, Fin.val_rev]; omega), hbot, finrank_bot] at hle
    have hmem : (⟨m - 1, by omega⟩ : Fin n) ∈ Finset.univ.filter fun k : Fin n ↦
        k.val < (⟨m, by omega⟩ : Fin (n + 1)).val ∧
        (⟨m + p - 1, by omega⟩ : Fin n) ≤ Equiv.Perm.pieriCycle n m p k :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
        by rw [Equiv.Perm.pieriCycle_apply_pred hm hmp]⟩
    have hpos := Finset.card_pos.mpr ⟨(⟨m - 1, by omega⟩ : Fin n), hmem⟩; omega
  · refine le_trans (card_pieriCycle_filter_le hm hp hmp i j) ?_
    split_ifs with hwin
    · exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp fun hbot ↦
        hne (le_bot_iff.mp (hbot ▸ inf_le_inf (F.mono (Fin.le_def.mpr hwin.1))
          ((stdCompleteFlag K n).mono (Fin.le_def.mpr (by simp; omega))))))
    · exact rank_le_finrank_inf_of_subspace (stdCompleteFlag K n) F i j

variable (K) in
/-- The **projected Richardson variety** $Y_w^u \coloneqq \varphi(X_w^u) \subseteq
\mathrm{Gr}_K(m, K^n)$. -/
noncomputable def projectedRichardsonGrass (m : ℕ) (hm : m ≤ n) (w u : Equiv.Perm (Fin n)) :
    Set (_root_.Grassmannian K m (Fin n → K)) := toGrassmannian hm '' richardsonVariety K w u

variable (K) in
theorem projectedRichardsonGrass_def (m : ℕ) (hm : m ≤ n) (w u : Equiv.Perm (Fin n)) :
    projectedRichardsonGrass K m hm w u = toGrassmannian hm '' richardsonVariety K w u := rfl

@[simp, grind =]
theorem mem_projectedRichardsonGrass_iff {hm : m ≤ n} {w u : Equiv.Perm (Fin n)}
    {U : _root_.Grassmannian K m (Fin n → K)} :
    U ∈ projectedRichardsonGrass K m hm w u ↔
      ∃ F ∈ richardsonVariety K w u, F.toGrassmannian hm = U := Iff.rfl

variable (K) in
/-- The **projective projected Richardson variety**
$Z_w^u \coloneqq \psi(\pi^{-1}(Y_w^u)) \subseteq \mathbb{P}(K^n)$. -/
noncomputable def projectedRichardsonProj (m : ℕ) (hm : m ≤ n) (w u : Equiv.Perm (Fin n)) :
    Set (Projectivization K (Fin n → K)) :=
  (PartialFlag.twoStepToProjectivization (K := K) (m := m) (V := Fin n → K)) ''
    ((PartialFlag.twoStepToGrassmannian (K := K) (m := m) (V := Fin n → K)) ⁻¹'
      projectedRichardsonGrass K m hm w u)

variable (K) in
theorem projectedRichardsonProj_def (m : ℕ) (hm : m ≤ n) (w u : Equiv.Perm (Fin n)) :
    projectedRichardsonProj K m hm w u =
      (PartialFlag.twoStepToProjectivization (K := K) (m := m) (V := Fin n → K)) ''
        ((PartialFlag.twoStepToGrassmannian (K := K) (m := m) (V := Fin n → K)) ⁻¹'
          projectedRichardsonGrass K m hm w u) := rfl

/-- Exact incidence characterization of $Z_w^u \subseteq \mathbb{P}(K^n)$. -/
theorem mem_projectedRichardsonProj_iff {hm : m ≤ n} {w u : Equiv.Perm (Fin n)}
    {L : Projectivization K (Fin n → K)} :
    L ∈ projectedRichardsonProj K m hm w u ↔
      ∃ F ∈ richardsonVariety K w u, L.submodule ≤ F.subspace ⟨m, Nat.lt_succ_of_le hm⟩ := by
  simp only [projectedRichardsonProj_def, Set.mem_image, Set.mem_preimage,
    mem_projectedRichardsonGrass_iff]
  refine ⟨fun ⟨P, ⟨F, hF, hPF⟩, hPL⟩ ↦ ?_, fun ⟨F, hF, hLF⟩ ↦ ?_⟩
  · subst hPL; rw [PartialFlag.twoStepToProjectivization_submodule]
    exact ⟨F, hF, (by simpa using (congrArg _root_.Grassmannian.submodule hPF).symm :
      P.subspace 1 = F.subspace ⟨m, Nat.lt_succ_of_le hm⟩) ▸ P.mono (by decide)⟩
  · exact ⟨mkTwoStepFlag hLF L.finrank_submodule (F.finrank_subspace ⟨m, Nat.lt_succ_of_le hm⟩),
      ⟨F, hF, _root_.Grassmannian.ext rfl⟩,
      Projectivization.submodule_injective (by simp [mkTwoStepFlag])⟩

end PieriCorrespondence

/-! ### Concrete nontrivial witnesses on $\mathbb{Q}^2$ and $\mathbb{Q}^3$ -/

section Witnesses

/-- Concrete witness for `stdSchubertVariety` and `oppSchubertVariety` on $\mathbb{Q}^2$. -/
theorem stdSchubertVariety_swap_fin_two_nontrivial_witness :
    (stdCompleteFlag ℚ 2 ∈ stdSchubertVariety ℚ (Equiv.swap (0 : Fin 2) 1)) ∧
    (stdOppositeFlag ℚ 2 ∉ stdSchubertVariety ℚ (Equiv.swap (0 : Fin 2) 1)) ∧
    (stdOppositeFlag ℚ 2 ∈ oppSchubertVariety ℚ (1 : Equiv.Perm (Fin 2))) ∧
    (stdCompleteFlag ℚ 2 ∉ oppSchubertVariety ℚ (1 : Equiv.Perm (Fin 2))) := by
  have hrev : (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) = Fin.revPerm := by
    ext i; fin_cases i <;> decide
  have hne : stdOppositeFlag ℚ 2 ≠ stdCompleteFlag ℚ 2 := fun h ↦ by
    have h1 := congrArg (fun F ↦ (Pi.single 1 (1 : ℚ) : Fin 2 → ℚ) ∈ F.subspace 1) h
    have hmem : (Pi.single 1 (1 : ℚ) : Fin 2 → ℚ) ∈ (stdOppositeFlag ℚ 2).subspace 1 :=
      mem_stdOppositeFlag_subspace_iff.mpr fun j hj ↦ by fin_cases j <;> simp_all
    have hnot : (Pi.single 1 (1 : ℚ) : Fin 2 → ℚ) ∉ (stdCompleteFlag ℚ 2).subspace 1 := by
      rw [mem_stdCompleteFlag_subspace_iff]; push Not; exact ⟨1, by decide, by simp⟩
    exact hnot (h1.mp hmem)
  exact ⟨by rw [stdSchubertVariety_def, hrev, schubertVariety_revPerm]; rfl,
    by rw [stdSchubertVariety_def, hrev, schubertVariety_revPerm]; exact hne,
    by rw [oppSchubertVariety_def, mul_one, schubertVariety_revPerm]; rfl,
    by rw [oppSchubertVariety_def, mul_one, schubertVariety_revPerm]; exact hne.symm⟩

/-- Concrete witness for `richardsonVariety` on $\mathbb{Q}^3$. -/
theorem richardsonVariety_fin_three_witness :
    (richardsonVariety ℚ (Equiv.swap (0 : Fin 3) 1) (Equiv.swap (0 : Fin 3) 2)).Nonempty ∧
    richardsonVariety ℚ (Equiv.swap (0 : Fin 3) 2) (Equiv.swap (0 : Fin 3) 1) = ∅ :=
  ⟨richardsonVariety_nonempty_iff.mpr (by decide), Set.eq_empty_iff_forall_notMem.mpr fun F hF ↦
    absurd (richardsonVariety_nonempty_iff.mp ⟨F, hF⟩) (by decide)⟩

/-- Concrete positive and negative witnesses for `specialGrassSchubertVariety` on $\mathbb{Q}^3$. -/
theorem specialGrassSchubertVariety_fin_three_witness :
    ((stdCompleteFlag ℚ 3).toGrassmannian (m := 1) (by omega) ∈
      specialGrassSchubertVariety ℚ 3 1 1 (by omega) (by omega)) ∧
    ((stdOppositeFlag ℚ 3).toGrassmannian (m := 1) (by omega) ∉
      specialGrassSchubertVariety ℚ 3 1 1 (by omega) (by omega)) := by
  refine ⟨fun hbot ↦ ?_, ?_⟩
  · rw [toGrassmannian_submodule] at hbot
    have h1 := (stdCompleteFlag ℚ 3).finrank_subspace 1
    have h0 : (stdCompleteFlag ℚ 3).subspace 1 = ⊥ :=
      le_bot_iff.mp (hbot ▸ le_inf le_rfl ((stdCompleteFlag ℚ 3).mono (by decide)))
    rw [h0, finrank_bot] at h1
    simp at h1
  · rw [mem_specialGrassSchubertVariety_iff, toGrassmannian_submodule, not_not,
      show (⟨3 - 1 - 1 + 1, by omega⟩ : Fin 4) = (1 : Fin 4).rev by decide, inf_comm]
    exact stdCompleteFlag_inf_stdOppositeFlag_eq_bot (1 : Fin 4)

end Witnesses

end CompleteFlag

end Module
