module

public import PaperLib.Combinatorics.PermutationPattern.TopStatistics

/-!
# Mesh Patterns, Grid Box Coordinates, and Occurrences

Foundational theory of Brändén–Claesson mesh patterns `p = (τ, R)` consisting of a nonempty
classical permutation pattern `τ : PatternPerm` of size `k` together with a set `R` of forbidden
unit grid squares in `{0, ..., k}²`. We develop symmetric and minus-antipodal shading classes,
grid box coordinate maps (`meshBoxX`, `meshBoxY`, `meshBox`) with sharp interval
characterizations, computable mesh pattern embeddings and occurrence counts (`MeshEmbedding`,
`meshEmbeddings`, `meshCount`, `ContainsMesh`, `AvoidsMesh`) on `Equiv.Perm (Fin n)` for all
`n : ℕ`, classical reduction, shading monotonicity, and concrete length-`3` benchmark witnesses.

## Main declarations

- `Combinatorics.MeshPattern`, `Combinatorics.MeshPattern.classical`,
  `Combinatorics.MeshPattern.ofBoxes`, `Combinatorics.MeshPattern.IsSymmetricShading`,
  `Combinatorics.MeshPattern.IsMinusAntipodalShading`.
- `Equiv.Perm.meshBoxX`, `Equiv.Perm.meshBoxY`, `Equiv.Perm.meshBox`,
  `Equiv.Perm.lt_iff_val_lt_meshBoxX`..`Equiv.Perm.meshBoxY_eq_iff`.
- `Equiv.Perm.MeshEmbedding`, `Equiv.Perm.meshEmbeddings`, `Equiv.Perm.meshCount`,
  `Equiv.Perm.ContainsMesh`, `Equiv.Perm.AvoidsMesh`, `Equiv.Perm.meshEmbeddingClassicalEquiv`,
  `Equiv.Perm.meshCount_le_meshCount_of_subset`, `Combinatorics.MeshPattern.example123Mesh`.

## References

* Shuzhen Lv, Philip B. Zhang, *Joint equidistributions of mesh patterns 123 and 321 with
  symmetric and minus-antipodal shadings*, arXiv:2501.00357 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

/-- A mesh pattern `(τ, R)` consisting of a nonempty classical permutation pattern `τ` of size
`k` together with a set `R` of shaded unit grid squares in `{0, ..., k} × {0, ..., k}`. -/
structure MeshPattern where
  /-- The underlying nonempty permutation pattern. -/
  pattern : PatternPerm
  /-- The set of shaded boxes `(x, y)` in `{0, ..., pattern.size}²`. -/
  shaded : Finset (Fin (pattern.size + 1) × Fin (pattern.size + 1))

namespace MeshPattern

section Core

/-- Two mesh patterns with equal underlying patterns and matching shaded boxes are equal. -/
theorem eq_of_pattern_eq {p q : MeshPattern} (hpat : p.pattern = q.pattern)
    (hsh : ∀ x y : Fin (p.pattern.size + 1),
      (x, y) ∈ p.shaded ↔
        (x.cast (congrArg (·.size + 1) hpat), y.cast (congrArg (·.size + 1) hpat)) ∈ q.shaded) :
    p = q := by
  cases p; cases q; dsimp at hpat; subst hpat; congr 1; ext ⟨x, y⟩; exact hsh x y

theorem ext_iff {p q : MeshPattern} :
    p = q ↔ ∃ hpat : p.pattern = q.pattern,
      ∀ x y : Fin (p.pattern.size + 1),
        (x, y) ∈ p.shaded ↔
          (x.cast (congrArg (·.size + 1) hpat),
            y.cast (congrArg (·.size + 1) hpat)) ∈ q.shaded :=
  ⟨fun h ↦ by subst h; exact ⟨rfl, fun _ _ ↦ Iff.rfl⟩,
   fun ⟨hpat, hsh⟩ ↦ eq_of_pattern_eq hpat hsh⟩

@[grind =] theorem mk_eq_mk_iff {τ : PatternPerm}
    {R₁ R₂ : Finset (Fin (τ.size + 1) × Fin (τ.size + 1))} :
    (⟨τ, R₁⟩ : MeshPattern) = ⟨τ, R₂⟩ ↔ R₁ = R₂ :=
  ⟨fun h ↦ by cases h; rfl, fun h ↦ by subst h; rfl⟩

instance instDecidableEq : DecidableEq MeshPattern := fun p q ↦
  if hpat : p.pattern = q.pattern then
    match p, q, hpat with
    | ⟨_, R₁⟩, ⟨_, R₂⟩, rfl =>
      if hR : R₁ = R₂ then isTrue (by subst hR; rfl) else isFalse (fun h ↦ hR (by cases h; rfl))
  else
    isFalse (fun h ↦ hpat (congrArg pattern h))

/-- View a classical permutation pattern `τ` as the unshaded mesh pattern `(τ, ∅)`. -/
@[expose] def classical (τ : PatternPerm) : MeshPattern := ⟨τ, ∅⟩

theorem classical_def (τ : PatternPerm) : classical τ = ⟨τ, ∅⟩ := rfl

@[simp, grind =] theorem pattern_classical (τ : PatternPerm) : (classical τ).pattern = τ := rfl

@[simp, grind =] theorem shaded_classical (τ : PatternPerm) : (classical τ).shaded = ∅ := rfl

theorem classical_injective : Function.Injective classical := fun _ _ h ↦ congrArg pattern h

@[simp, grind =] theorem classical_inj {σ τ : PatternPerm} :
    classical σ = classical τ ↔ σ = τ := classical_injective.eq_iff

/-- Construct a mesh pattern `(τ, R)` from a list of 0-indexed grid box coordinates
`(x, y) ∈ {0, ..., τ.size}²`. Computable so concrete mesh patterns evaluate by `decide`. -/
@[expose] def ofBoxes (τ : PatternPerm) (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ τ.size ∧ b.2 ≤ τ.size) : MeshPattern where
  pattern := τ
  shaded := (boxes.attach.map fun ⟨b, hb⟩ ↦
    (⟨b.1, Nat.lt_succ_of_le (h b hb).1⟩, ⟨b.2, Nat.lt_succ_of_le (h b hb).2⟩)).toFinset

theorem ofBoxes_def (τ : PatternPerm) (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ τ.size ∧ b.2 ≤ τ.size) :
    ofBoxes τ boxes h =
      ⟨τ, (boxes.attach.map fun ⟨b, hb⟩ ↦
        (⟨b.1, Nat.lt_succ_of_le (h b hb).1⟩,
          ⟨b.2, Nat.lt_succ_of_le (h b hb).2⟩)).toFinset⟩ := rfl

@[simp, grind =] theorem pattern_ofBoxes (τ : PatternPerm) (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ τ.size ∧ b.2 ≤ τ.size) :
    (ofBoxes τ boxes h).pattern = τ := rfl

@[simp, grind =] theorem mem_shaded_ofBoxes (τ : PatternPerm) (boxes : List (ℕ × ℕ))
    (h : ∀ b ∈ boxes, b.1 ≤ τ.size ∧ b.2 ≤ τ.size)
    (c : Fin (τ.size + 1) × Fin (τ.size + 1)) :
    c ∈ (ofBoxes τ boxes h).shaded ↔ (c.1.val, c.2.val) ∈ boxes := by
  rcases c with ⟨c₁, c₂⟩
  change (c₁, c₂) ∈ (boxes.attach.map fun ⟨b, hb⟩ ↦
    (⟨b.1, Nat.lt_succ_of_le (h b hb).1⟩, ⟨b.2, Nat.lt_succ_of_le (h b hb).2⟩)).toFinset ↔ _
  simp only [List.mem_toFinset, List.mem_map, List.mem_attach, true_and, Subtype.exists]
  refine ⟨fun ⟨⟨x, y⟩, hb, heq⟩ ↦ ?_,
    fun hc ↦ ⟨(c₁.val, c₂.val), hc, Prod.ext (Fin.ext rfl) (Fin.ext rfl)⟩⟩
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩; exact hb

@[simp, grind =] theorem ofBoxes_nil (τ : PatternPerm)
    (h : ∀ b ∈ ([] : List (ℕ × ℕ)), b.1 ≤ τ.size ∧ b.2 ≤ τ.size) :
    ofBoxes τ [] h = classical τ := rfl

instance instNontrivial : Nontrivial MeshPattern :=
  ⟨⟨classical PatternPerm.perm1, classical PatternPerm.perm12, by decide⟩⟩

end Core

section ShadingClasses

/-- A mesh pattern `p = (τ, R)` has symmetric shading when `(x, y) ∈ R` implies `(y, x) ∈ R` for
all `x, y ∈ {0, ..., τ.size}`. -/
@[expose] def IsSymmetricShading (p : MeshPattern) : Prop :=
  ∀ x y, (x, y) ∈ p.shaded → (y, x) ∈ p.shaded

theorem isSymmetricShading_def (p : MeshPattern) :
    p.IsSymmetricShading ↔ ∀ x y, (x, y) ∈ p.shaded → (y, x) ∈ p.shaded := Iff.rfl

instance instDecidableIsSymmetricShading (p : MeshPattern) : Decidable p.IsSymmetricShading :=
  inferInstanceAs (Decidable (∀ x y, (x, y) ∈ p.shaded → (y, x) ∈ p.shaded))

theorem IsSymmetricShading.mem_comm {p : MeshPattern} (hp : p.IsSymmetricShading)
    {x y : Fin (p.pattern.size + 1)} : (x, y) ∈ p.shaded ↔ (y, x) ∈ p.shaded :=
  ⟨hp x y, hp y x⟩

@[simp] theorem isSymmetricShading_classical (τ : PatternPerm) :
    (classical τ).IsSymmetricShading := fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)

/-- A mesh pattern `p = (τ, R)` has minus-antipodal shading when for every off-diagonal pair
`x ≠ y` in `{0, ..., τ.size}`, exactly one of `(x, y)` and `(y, x)` lies in `R`. -/
@[expose] def IsMinusAntipodalShading (p : MeshPattern) : Prop :=
  ∀ x y, x ≠ y → ((x, y) ∈ p.shaded ↔ (y, x) ∉ p.shaded)

theorem isMinusAntipodalShading_def (p : MeshPattern) :
    p.IsMinusAntipodalShading ↔ ∀ x y, x ≠ y → ((x, y) ∈ p.shaded ↔ (y, x) ∉ p.shaded) :=
  Iff.rfl

instance instDecidableIsMinusAntipodalShading (p : MeshPattern) :
    Decidable p.IsMinusAntipodalShading :=
  inferInstanceAs (Decidable (∀ x y, x ≠ y → ((x, y) ∈ p.shaded ↔ (y, x) ∉ p.shaded)))

/-- No mesh pattern simultaneously has symmetric shading and minus-antipodal shading, since
`0 < p.pattern.size` gives distinct grid coordinates `0 ≠ 1` in `Fin (p.pattern.size + 1)`. -/
theorem IsSymmetricShading.not_isMinusAntipodalShading {p : MeshPattern}
    (hsym : p.IsSymmetricShading) : ¬ p.IsMinusAntipodalShading := fun hanti ↦ by
  have hne : (⟨0, Nat.succ_pos _⟩ : Fin (p.pattern.size + 1)) ≠
      ⟨1, Nat.succ_lt_succ p.pattern.size_pos⟩ := by simp
  exact iff_not_self
    ((hanti ⟨0, Nat.succ_pos _⟩ ⟨1, Nat.succ_lt_succ p.pattern.size_pos⟩ hne).trans
      (not_congr (hsym.mem_comm (x := ⟨1, Nat.succ_lt_succ p.pattern.size_pos⟩)
        (y := ⟨0, Nat.succ_pos _⟩))))

theorem IsMinusAntipodalShading.not_isSymmetricShading {p : MeshPattern}
    (hanti : p.IsMinusAntipodalShading) : ¬ p.IsSymmetricShading :=
  fun hsym ↦ hsym.not_isMinusAntipodalShading hanti

end ShadingClasses
end MeshPattern
end Combinatorics

namespace Equiv.Perm
open Combinatorics

section BoxCoordinates

/-- Horizontal mesh box coordinate of `q : Fin n` relative to an order-embedding
`e : Fin k ↪o Fin n`, counting pattern positions strictly to the left of `q`. -/
@[expose] def meshBoxX {k n : ℕ} (e : Fin k ↪o Fin n) (q : Fin n) : Fin (k + 1) :=
  ⟨(Finset.univ.filter fun t : Fin k ↦ e t < q).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩

/-- Vertical mesh box coordinate of `q : Fin n` relative to `e : Fin k ↪o Fin n` and
`ω : Perm (Fin n)`, counting pattern values strictly below `ω q`. -/
@[expose] def meshBoxY {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) (q : Fin n) :
    Fin (k + 1) :=
  ⟨(Finset.univ.filter fun t : Fin k ↦ ω (e t) < ω q).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩

/-- Planar mesh box `(meshBoxX e q, meshBoxY e ω q) ∈ Fin (k + 1) × Fin (k + 1)` into which entry
`(q, ω q)` falls relative to `(e, ω)`. -/
@[expose] def meshBox {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) (q : Fin n) :
    Fin (k + 1) × Fin (k + 1) := (meshBoxX e q, meshBoxY e ω q)

theorem meshBoxX_def {k n : ℕ} (e : Fin k ↪o Fin n) (q : Fin n) :
    meshBoxX e q =
      ⟨(Finset.univ.filter fun t : Fin k ↦ e t < q).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩ := rfl

theorem meshBoxY_def {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) (q : Fin n) :
    meshBoxY e ω q =
      ⟨(Finset.univ.filter fun t : Fin k ↦ ω (e t) < ω q).card,
        Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq (Finset.card_fin k))⟩ := rfl

theorem meshBox_def {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) (q : Fin n) :
    meshBox e ω q = (meshBoxX e q, meshBoxY e ω q) := rfl

@[simp, grind =] theorem fst_meshBox {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n))
    (q : Fin n) : (meshBox e ω q).1 = meshBoxX e q := rfl

@[simp, grind =] theorem snd_meshBox {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n))
    (q : Fin n) : (meshBox e ω q).2 = meshBoxY e ω q := rfl

@[simp, grind =] theorem val_meshBoxX {k n : ℕ} (e : Fin k ↪o Fin n) (q : Fin n) :
    (meshBoxX e q).val = (Finset.univ.filter fun t : Fin k ↦ e t < q).card := rfl

@[simp, grind =] theorem val_meshBoxY {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n))
    (q : Fin n) :
    (meshBoxY e ω q).val = (Finset.univ.filter fun t : Fin k ↦ ω (e t) < ω q).card := rfl

/-- Sharp lower horizontal region characterization: `e t < q` iff `t < meshBoxX e q`. -/
theorem lt_iff_val_lt_meshBoxX {k n : ℕ} (e : Fin k ↪o Fin n) (q : Fin n) (t : Fin k) :
    e t < q ↔ t.val < (meshBoxX e q).val := by
  rw [val_meshBoxX]
  refine ⟨fun hlt ↦ ?_, fun hcard ↦ ?_⟩
  · have hsub : Finset.Iic t ⊆ Finset.univ.filter (fun u : Fin k ↦ e u < q) := fun u hu ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ u,
        lt_of_le_of_lt (e.monotone (Finset.mem_Iic.mp hu)) hlt⟩
    have hcard := Finset.card_le_card hsub; rw [Fin.card_Iic] at hcard; omega
  · by_contra hnot
    have hsub : Finset.univ.filter (fun u : Fin k ↦ e u < q) ⊆ Finset.Iio t := fun u hu ↦
      Finset.mem_Iio.mpr
        (e.lt_iff_lt.mp (lt_of_lt_of_le (Finset.mem_filter.mp hu).2 (not_lt.mp hnot)))
    have hcard' := Finset.card_le_card hsub; rw [Fin.card_Iio] at hcard'; omega

theorem le_iff_val_meshBoxX_le {k n : ℕ} (e : Fin k ↪o Fin n) (q : Fin n) (t : Fin k) :
    q ≤ e t ↔ (meshBoxX e q).val ≤ t.val := by
  rw [← not_lt, lt_iff_val_lt_meshBoxX, not_lt]

theorem lt_iff_val_meshBoxX_le {k n : ℕ} (e : Fin k ↪o Fin n) {q : Fin n}
    (hq : q ∉ Finset.univ.map e.toEmbedding) (t : Fin k) :
    q < e t ↔ (meshBoxX e q).val ≤ t.val := by
  have hne : q ≠ e t := fun heq ↦ hq (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, heq.symm⟩)
  rw [lt_iff_le_and_ne, and_iff_left hne, le_iff_val_meshBoxX_le]

private def valueOrderEmb {k n : ℕ} {σ : Perm (Fin k)} {e : Fin k ↪o Fin n} {ω : Perm (Fin n)}
    (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) σ) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r ↦ ω (e (σ.symm r))) fun r₁ r₂ hr ↦
    (hiso (σ.symm r₁) (σ.symm r₂)).mpr (by simpa only [Equiv.apply_symm_apply] using hr)

private lemma val_meshBoxY_eq_val_meshBoxX_valueOrderEmb {k n : ℕ} {σ : Perm (Fin k)}
    {e : Fin k ↪o Fin n} {ω : Perm (Fin n)}
    (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) σ) (q : Fin n) :
    (meshBoxY e ω q).val = (meshBoxX (valueOrderEmb hiso) (ω q)).val := by
  rw [val_meshBoxY, val_meshBoxX]
  refine Finset.card_bij (fun t _ ↦ σ t) (fun t ht ↦ ?_) (fun _ _ _ _ h ↦ σ.injective h)
    fun r hr ↦ ⟨σ.symm r, ?_, σ.apply_symm_apply r⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    change ω (e (σ.symm (σ t))) < ω q; rwa [Equiv.symm_apply_apply]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢; exact hr

/-- Sharp lower vertical region characterization when `i ↦ ω (e i)` is order-isomorphic to
`τ.perm`. -/
theorem lt_iff_val_lt_meshBoxY {n : ℕ} {τ : PatternPerm} {e : Fin τ.size ↪o Fin n}
    {ω : Perm (Fin n)} (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm)
    (q : Fin n) (r : Fin τ.size) :
    ω (e (τ.perm.symm r)) < ω q ↔ r.val < (meshBoxY e ω q).val := by
  rw [val_meshBoxY_eq_val_meshBoxX_valueOrderEmb hiso q]
  exact lt_iff_val_lt_meshBoxX (valueOrderEmb hiso) (ω q) r

theorem le_iff_val_meshBoxY_le {n : ℕ} {τ : PatternPerm} {e : Fin τ.size ↪o Fin n}
    {ω : Perm (Fin n)} (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm)
    (q : Fin n) (r : Fin τ.size) :
    ω q ≤ ω (e (τ.perm.symm r)) ↔ (meshBoxY e ω q).val ≤ r.val := by
  rw [← not_lt, lt_iff_val_lt_meshBoxY hiso q r, not_lt]

theorem lt_iff_val_meshBoxY_le {n : ℕ} {τ : PatternPerm} {e : Fin τ.size ↪o Fin n}
    {ω : Perm (Fin n)} (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm) {q : Fin n}
    (hq : q ∉ Finset.univ.map e.toEmbedding) (r : Fin τ.size) :
    ω q < ω (e (τ.perm.symm r)) ↔ (meshBoxY e ω q).val ≤ r.val := by
  have hne : ω q ≠ ω (e (τ.perm.symm r)) := fun heq ↦
    hq (Finset.mem_map.mpr ⟨τ.perm.symm r, Finset.mem_univ _, (ω.injective heq).symm⟩)
  rw [lt_iff_le_and_ne, and_iff_left hne, le_iff_val_meshBoxY_le hiso q r]

theorem meshBoxX_eq_iff {k n : ℕ} (e : Fin k ↪o Fin n) (q : Fin n) (x : Fin (k + 1)) :
    meshBoxX e q = x ↔
      (∀ t : Fin k, t.val < x.val → e t < q) ∧ (∀ t : Fin k, x.val ≤ t.val → q ≤ e t) := by
  refine ⟨?_, fun ⟨hlt, hge⟩ ↦ Fin.ext ?_⟩
  · rintro rfl
    exact ⟨fun t ht ↦ (lt_iff_val_lt_meshBoxX e q t).mpr ht,
      fun t ht ↦ (le_iff_val_meshBoxX_le e q t).mpr ht⟩
  · rcases lt_trichotomy (meshBoxX e q).val x.val with h | h | h
    · have hk : (meshBoxX e q).val < k := lt_of_lt_of_le h (Nat.le_of_lt_succ x.isLt)
      exact False.elim (lt_irrefl _ ((lt_iff_val_lt_meshBoxX e q ⟨(meshBoxX e q).val, hk⟩).mp
        (hlt ⟨(meshBoxX e q).val, hk⟩ h)))
    · exact h
    · have hk : x.val < k := lt_of_lt_of_le h (Nat.le_of_lt_succ (meshBoxX e q).isLt)
      exact False.elim (not_le_of_gt h ((le_iff_val_meshBoxX_le e q ⟨x.val, hk⟩).mp
        (hge ⟨x.val, hk⟩ le_rfl)))

theorem meshBoxY_eq_iff {n : ℕ} {τ : PatternPerm} {e : Fin τ.size ↪o Fin n} {ω : Perm (Fin n)}
    (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm) (q : Fin n) (y : Fin (τ.size + 1)) :
    meshBoxY e ω q = y ↔
      (∀ r : Fin τ.size, r.val < y.val → ω (e (τ.perm.symm r)) < ω q) ∧
        (∀ r : Fin τ.size, y.val ≤ r.val → ω q ≤ ω (e (τ.perm.symm r))) := by
  have heq : meshBoxY e ω q = meshBoxX (valueOrderEmb hiso) (ω q) :=
    Fin.ext (val_meshBoxY_eq_val_meshBoxX_valueOrderEmb hiso q)
  rw [heq, meshBoxX_eq_iff]; rfl

end BoxCoordinates

section MeshEmbeddings

/-- An occurrence (mesh embedding) of a mesh pattern `p = (τ, R)` in a permutation
`ω : Perm (Fin n)`, consisting of a strictly increasing position map whose values under `ω` are
order-isomorphic to `τ` and such that no remaining position falls into a shaded box of `p`. -/
structure MeshEmbedding {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) where
  /-- The strictly increasing map of pattern positions into `Fin n`. -/
  toOrderEmbedding : Fin p.pattern.size ↪o Fin n
  /-- Preservation of relative order on values. -/
  orderIso_values : IsOrderIsomorphic (fun i ↦ ω (toOrderEmbedding i)) p.pattern.perm
  /-- Every non-pattern entry avoids all shaded boxes of `p`. -/
  avoids_shaded :
    ∀ q : Fin n, q ∉ Finset.univ.map toOrderEmbedding.toEmbedding →
      meshBox toOrderEmbedding ω q ∉ p.shaded

namespace MeshEmbedding
variable {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)}

instance instFunLike : FunLike (MeshEmbedding p ω) (Fin p.pattern.size) (Fin n) where
  coe f := f.toOrderEmbedding
  coe_injective f g h := by cases f; cases g; congr; exact DFunLike.coe_injective h

@[simp] theorem coe_toOrderEmbedding (f : MeshEmbedding p ω) : ⇑f.toOrderEmbedding = ⇑f := rfl

@[ext] theorem ext {f g : MeshEmbedding p ω} (h : ∀ i, f i = g i) : f = g := DFunLike.ext f g h

instance instDecidableEq : DecidableEq (MeshEmbedding p ω) := fun f g ↦
  decidable_of_iff (∀ i, f i = g i) ⟨ext, fun h i ↦ congrArg (· i) h⟩

theorem strictMono (f : MeshEmbedding p ω) : StrictMono f := f.toOrderEmbedding.strictMono

theorem injective (f : MeshEmbedding p ω) : Function.Injective f := f.toOrderEmbedding.injective

theorem apply_lt_iff (f : MeshEmbedding p ω) (i j : Fin p.pattern.size) :
    ω (f i) < ω (f j) ↔ p.pattern.perm i < p.pattern.perm j := f.orderIso_values i j

/-- The image finset of positions in `Fin n` selected by a mesh embedding `f`. -/
@[expose] def img (f : MeshEmbedding p ω) : Finset (Fin n) :=
  Finset.univ.map f.toOrderEmbedding.toEmbedding

theorem img_def (f : MeshEmbedding p ω) :
    f.img = Finset.univ.map f.toOrderEmbedding.toEmbedding := rfl

@[simp, grind =] theorem mem_img {f : MeshEmbedding p ω} {x : Fin n} :
    x ∈ f.img ↔ ∃ i, f i = x := by simp [img]

@[simp, grind =] theorem card_img (f : MeshEmbedding p ω) : f.img.card = p.pattern.size := by
  simp [img]

theorem img_nonempty (f : MeshEmbedding p ω) : f.img.Nonempty :=
  Finset.card_pos.mp (f.card_img.symm ▸ p.pattern.size_pos)

theorem meshBox_notMem_shaded (f : MeshEmbedding p ω) {q : Fin n} (hq : q ∉ f.img) :
    meshBox f.toOrderEmbedding ω q ∉ p.shaded := f.avoids_shaded q hq

/-- Two mesh embeddings of `p` into `ω` with equal image finsets are equal. -/
theorem eq_of_img_eq {f g : MeshEmbedding p ω} (h : f.img = g.img) : f = g := by
  let u₁ : Fin p.pattern.size → Fin p.pattern.size := fun i ↦
    (f.img.orderIsoOfFin f.card_img).symm ⟨f i, mem_img.mpr ⟨i, rfl⟩⟩
  have hu₁ : StrictMono u₁ := fun _ _ hij ↦
    (f.img.orderIsoOfFin f.card_img).symm.strictMono
      (show (⟨f _, _⟩ : f.img) < ⟨f _, _⟩ from f.strictMono hij)
  let u₂ : Fin p.pattern.size → Fin p.pattern.size := fun i ↦
    (f.img.orderIsoOfFin f.card_img).symm ⟨g i, h.symm ▸ mem_img.mpr ⟨i, rfl⟩⟩
  have hu₂ : StrictMono u₂ := fun _ _ hij ↦
    (f.img.orderIsoOfFin f.card_img).symm.strictMono
      (show (⟨g _, _⟩ : f.img) < ⟨g _, _⟩ from g.strictMono hij)
  refine ext fun i ↦ ?_
  have heq : u₁ i = u₂ i := (congrFun hu₁.eq_id i).trans (congrFun hu₂.eq_id i).symm
  exact congrArg Subtype.val ((f.img.orderIsoOfFin f.card_img).symm.injective heq)

theorem img_injective (p : MeshPattern) (ω : Perm (Fin n)) :
    Function.Injective (@img n p ω) := fun _ _ h ↦ eq_of_img_eq h

/-- Transport a mesh embedding along an inclusion of shaded-box sets on the same pattern. -/
@[expose] def ofShadedSubset {p q : MeshPattern} (hpat : p.pattern = q.pattern)
    (hsub : ∀ x y : Fin (q.pattern.size + 1), (x, y) ∈ q.shaded →
      (x.cast (congrArg (·.size + 1) hpat.symm),
        y.cast (congrArg (·.size + 1) hpat.symm)) ∈ p.shaded)
    (f : MeshEmbedding p ω) : MeshEmbedding q ω where
  toOrderEmbedding := (Fin.castOrderIso (congrArg (·.size) hpat.symm)).toOrderEmbedding.trans
    f.toOrderEmbedding
  orderIso_values := by
    cases p; cases q; dsimp only at hpat; subst hpat; exact f.orderIso_values
  avoids_shaded := by
    cases p; cases q; dsimp only at hpat; subst hpat
    exact fun x hx hmem ↦ f.avoids_shaded x hx (hsub _ _ hmem)

@[simp, grind =] theorem ofShadedSubset_apply {p q : MeshPattern} (hpat : p.pattern = q.pattern)
    (hsub : ∀ x y : Fin (q.pattern.size + 1), (x, y) ∈ q.shaded →
      (x.cast (congrArg (·.size + 1) hpat.symm),
        y.cast (congrArg (·.size + 1) hpat.symm)) ∈ p.shaded)
    (f : MeshEmbedding p ω) (i : Fin q.pattern.size) :
    ofShadedSubset hpat hsub f i = f (i.cast (congrArg (·.size) hpat.symm)) := rfl

theorem ofShadedSubset_injective {p q : MeshPattern} (hpat : p.pattern = q.pattern)
    (hsub : ∀ x y : Fin (q.pattern.size + 1), (x, y) ∈ q.shaded →
      (x.cast (congrArg (·.size + 1) hpat.symm),
        y.cast (congrArg (·.size + 1) hpat.symm)) ∈ p.shaded) :
    Function.Injective (ofShadedSubset (ω := ω) hpat hsub) := by
  cases p; cases q; dsimp only at hpat; subst hpat
  exact fun _ _ h ↦ ext fun i ↦ DFunLike.congr_fun h i

end MeshEmbedding

private lemma map_univ_cast_enumFinset {n k : ℕ} (T : Finset (Fin n)) (hT : T.card = k) :
    Finset.univ.map
      ((Fin.castOrderIso hT.symm).toOrderEmbedding.trans
        (PatternPerm.enumFinset T)).toEmbedding = T := by
  ext x; rw [Finset.mem_map]
  change (∃ i : Fin k, i ∈ Finset.univ ∧ PatternPerm.enumFinset T (i.cast hT.symm) = x) ↔ x ∈ T
  refine ⟨fun ⟨_, _, h⟩ ↦ h ▸ PatternPerm.enumFinset_mem T _, fun hx ↦ ?_⟩
  have hx' : x ∈ Finset.univ.map (PatternPerm.enumFinset T).toEmbedding :=
    (PatternPerm.map_univ_enumFinset T).symm ▸ hx
  rcases Finset.mem_map.mp hx' with ⟨j, _, rfl⟩
  exact ⟨j.cast hT, Finset.mem_univ _, by simp⟩

/-- The computable, kernel-reducible finset of all mesh embeddings of `p` into `ω`. -/
@[expose] def meshEmbeddings {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    Finset (MeshEmbedding p ω) :=
  let embOf :
      {S : Finset (Fin n) //
        S ∈ Finset.powersetCard p.pattern.size (Finset.univ : Finset (Fin n))} →
        (Fin p.pattern.size ↪o Fin n) := fun S ↦
    (Fin.castOrderIso (Finset.mem_powersetCard.mp S.property).2.symm).toOrderEmbedding.trans
      (PatternPerm.enumFinset S.val)
  let P :
      {S : Finset (Fin n) //
        S ∈ Finset.powersetCard p.pattern.size (Finset.univ : Finset (Fin n))} → Prop :=
    fun S ↦
      (∀ i j : Fin p.pattern.size, ω (embOf S i) < ω (embOf S j) ↔
        p.pattern.perm i < p.pattern.perm j) ∧
      (∀ q : Fin n, q ∉ S.val → meshBox (embOf S) ω q ∉ p.shaded)
  ((Finset.powersetCard p.pattern.size (Finset.univ : Finset (Fin n))).attach.filter P).attach.map
    ⟨fun S ↦
      { toOrderEmbedding := embOf S.val
        orderIso_values := (Finset.mem_filter.mp S.property).2.1
        avoids_shaded := fun q hq ↦ (Finset.mem_filter.mp S.property).2.2 q <| by
          rwa [map_univ_cast_enumFinset S.val.val
              (Finset.mem_powersetCard.mp S.val.property).2] at hq },
      fun S₁ S₂ h ↦ Subtype.ext <| Subtype.ext <| by
        rw [← map_univ_cast_enumFinset S₁.val.val (Finset.mem_powersetCard.mp S₁.val.property).2,
            ← map_univ_cast_enumFinset S₂.val.val (Finset.mem_powersetCard.mp S₂.val.property).2]
        exact congrArg MeshEmbedding.img h⟩

@[simp] theorem mem_meshEmbeddings {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)}
    (f : MeshEmbedding p ω) : f ∈ ω.meshEmbeddings p := by
  dsimp only [meshEmbeddings]
  have hmem : f.img ∈ Finset.powersetCard p.pattern.size (Finset.univ : Finset (Fin n)) :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, f.card_img⟩
  let eS : Fin p.pattern.size ↪o Fin n :=
    (Fin.castOrderIso (Finset.mem_powersetCard.mp hmem).2.symm).toOrderEmbedding.trans
      (PatternPerm.enumFinset f.img)
  have heS_eq : eS = f.toOrderEmbedding := by
    have himg : Finset.univ.map eS.toEmbedding = f.img :=
      map_univ_cast_enumFinset f.img f.card_img
    let g : Fin p.pattern.size → Fin p.pattern.size := fun i ↦
      (f.img.orderIsoOfFin f.card_img).symm
        ⟨eS i, himg ▸ Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
    have hg : StrictMono g := fun _ _ hij ↦
      (f.img.orderIsoOfFin f.card_img).symm.strictMono
        (show (⟨eS _, _⟩ : f.img) < ⟨eS _, _⟩ from eS.strictMono hij)
    let u : Fin p.pattern.size → Fin p.pattern.size := fun i ↦
      (f.img.orderIsoOfFin f.card_img).symm ⟨f i, MeshEmbedding.mem_img.mpr ⟨i, rfl⟩⟩
    have hu : StrictMono u := fun _ _ hij ↦
      (f.img.orderIsoOfFin f.card_img).symm.strictMono
        (show (⟨f _, _⟩ : f.img) < ⟨f _, _⟩ from f.strictMono hij)
    refine DFunLike.ext _ _ fun i ↦ ?_
    have heq : g i = u i := (congrFun hg.eq_id i).trans (congrFun hu.eq_id i).symm
    exact congrArg Subtype.val ((f.img.orderIsoOfFin f.card_img).symm.injective heq)
  refine Finset.mem_map.mpr ⟨⟨⟨f.img, hmem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _,
    ⟨fun i j ↦ by
      change ω (eS i) < ω (eS j) ↔ p.pattern.perm i < p.pattern.perm j
      rw [heS_eq]; exact f.apply_lt_iff i j,
     fun q hq ↦ by
      change meshBox eS ω q ∉ p.shaded
      rw [heS_eq]; exact f.avoids_shaded q hq⟩⟩⟩,
    Finset.mem_attach _ _,
    MeshEmbedding.ext fun i ↦ congrArg (fun e : Fin p.pattern.size ↪o Fin n ↦ e i) heS_eq⟩

instance instFintypeMeshEmbedding {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    Fintype (MeshEmbedding p ω) where
  elems := ω.meshEmbeddings p
  complete := mem_meshEmbeddings

/-- The number of occurrences of a mesh pattern `p` in a permutation `ω : Perm (Fin n)`. -/
@[expose] def meshCount {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) : ℕ :=
  (ω.meshEmbeddings p).card

theorem meshCount_def {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    ω.meshCount p = (ω.meshEmbeddings p).card := rfl

theorem meshCount_eq_card {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    ω.meshCount p = Fintype.card (MeshEmbedding p ω) := rfl

/-- A permutation `ω : Perm (Fin n)` contains the mesh pattern `p` when there exists at least one
mesh embedding of `p` into `ω`. -/
@[expose] def ContainsMesh {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) : Prop :=
  Nonempty (MeshEmbedding p ω)

/-- A permutation `ω : Perm (Fin n)` avoids the mesh pattern `p` when it has no mesh embeddings of
`p`. -/
@[expose] def AvoidsMesh {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) : Prop := ¬ ω.ContainsMesh p

theorem containsMesh_def {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    ω.ContainsMesh p ↔ Nonempty (MeshEmbedding p ω) := Iff.rfl

theorem avoidsMesh_def {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    ω.AvoidsMesh p ↔ ¬ ω.ContainsMesh p := Iff.rfl

@[simp, grind =] theorem avoidsMesh_iff {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    ω.AvoidsMesh p ↔ ¬ ω.ContainsMesh p := Iff.rfl

theorem meshCount_pos_iff {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)} :
    0 < ω.meshCount p ↔ ω.ContainsMesh p := by
  rw [meshCount_def, Finset.card_pos, containsMesh_def]
  exact ⟨fun ⟨f, _⟩ ↦ ⟨f⟩, fun ⟨f⟩ ↦ ⟨f, mem_meshEmbeddings f⟩⟩

@[simp, grind =] theorem meshCount_eq_zero_iff {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)} :
    ω.meshCount p = 0 ↔ ω.AvoidsMesh p := by
  rw [avoidsMesh_iff, ← meshCount_pos_iff, Nat.pos_iff_ne_zero, not_not]

instance instDecidableContainsMesh {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    Decidable (ω.ContainsMesh p) :=
  decidable_of_iff (0 < ω.meshCount p) meshCount_pos_iff

instance instDecidableAvoidsMesh {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    Decidable (ω.AvoidsMesh p) :=
  inferInstanceAs (Decidable (¬ ω.ContainsMesh p))

/-- Occurrence count of `p` in `ω : Perm (Fin n)` is bounded by `n.choose p.pattern.size`. -/
theorem meshCount_le_choose {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    ω.meshCount p ≤ n.choose p.pattern.size := by
  rw [meshCount_def, meshEmbeddings, Finset.card_map, Finset.card_attach]
  exact (Finset.card_filter_le _ _).trans (by simp [Finset.card_powersetCard])

theorem size_le_of_containsMesh {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)}
    (h : ω.ContainsMesh p) : p.pattern.size ≤ n := by
  rcases h with ⟨f⟩; simpa using Fintype.card_le_of_injective f f.injective

theorem not_containsMesh_of_lt {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n))
    (h : n < p.pattern.size) : ¬ ω.ContainsMesh p :=
  fun hc ↦ not_le_of_gt h (size_le_of_containsMesh hc)

theorem avoidsMesh_of_lt {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n))
    (h : n < p.pattern.size) : ω.AvoidsMesh p := not_containsMesh_of_lt p ω h

theorem meshCount_eq_zero_of_lt {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n))
    (h : n < p.pattern.size) : ω.meshCount p = 0 :=
  meshCount_eq_zero_iff.mpr (avoidsMesh_of_lt p ω h)

@[simp] theorem not_containsMesh_zero (p : MeshPattern) (ω : Perm (Fin 0)) :
    ¬ ω.ContainsMesh p := not_containsMesh_of_lt p ω p.pattern.size_pos

theorem avoidsMesh_zero (p : MeshPattern) (ω : Perm (Fin 0)) : ω.AvoidsMesh p :=
  avoidsMesh_of_lt p ω p.pattern.size_pos

@[simp, grind =] theorem meshCount_zero (p : MeshPattern) (ω : Perm (Fin 0)) :
    ω.meshCount p = 0 := meshCount_eq_zero_iff.mpr (avoidsMesh_zero p ω)

/-- Canonical bijection between mesh embeddings of `MeshPattern.classical τ` into `ω` (`0 < n`)
and classical pattern embeddings `PatternEmbedding τ (PatternPerm.ofPerm hn ω)`. -/
@[expose] def meshEmbeddingClassicalEquiv {n : ℕ} (hn : 0 < n) (τ : PatternPerm)
    (ω : Perm (Fin n)) :
    MeshEmbedding (MeshPattern.classical τ) ω ≃
      PatternEmbedding τ (PatternPerm.ofPerm hn ω) where
  toFun f := ⟨f.toOrderEmbedding, f.orderIso_values⟩
  invFun g := ⟨g.toOrderEmbedding, g.orderIso_values, fun _ _ ↦ Finset.notMem_empty _⟩
  left_inv _ := MeshEmbedding.ext fun _ ↦ rfl
  right_inv _ := PatternEmbedding.ext fun _ ↦ rfl

@[grind =] theorem meshEmbeddingClassicalEquiv_apply {n : ℕ} (hn : 0 < n) (τ : PatternPerm)
    (ω : Perm (Fin n)) (f : MeshEmbedding (MeshPattern.classical τ) ω) (i : Fin τ.size) :
    meshEmbeddingClassicalEquiv hn τ ω f i = f i := rfl

@[grind =] theorem meshEmbeddingClassicalEquiv_symm_apply {n : ℕ} (hn : 0 < n)
    (τ : PatternPerm) (ω : Perm (Fin n))
    (g : PatternEmbedding τ (PatternPerm.ofPerm hn ω)) (i : Fin τ.size) :
    (meshEmbeddingClassicalEquiv hn τ ω).symm g i = g i := rfl

@[simp, grind =] theorem containsMesh_classical_iff {n : ℕ} (τ : PatternPerm) (ω : Perm (Fin n)) :
    ω.ContainsMesh (MeshPattern.classical τ) ↔ ω.ContainsPattern τ := by
  rw [containsMesh_def, containsPattern_iff_exists_orderEmbedding]
  exact ⟨fun ⟨f⟩ ↦ ⟨f.toOrderEmbedding, f.orderIso_values⟩,
    fun ⟨e, hiso⟩ ↦ ⟨⟨e, hiso, fun _ _ ↦ Finset.notMem_empty _⟩⟩⟩

@[grind =] theorem avoidsMesh_classical_iff {n : ℕ} (τ : PatternPerm) (ω : Perm (Fin n)) :
    ω.AvoidsMesh (MeshPattern.classical τ) ↔ ω.AvoidsPattern τ := by
  rw [avoidsMesh_iff, avoidsPattern_iff, containsMesh_classical_iff]

theorem meshCount_classical_eq {n : ℕ} (hn : 0 < n) (τ : PatternPerm) (ω : Perm (Fin n)) :
    ω.meshCount (MeshPattern.classical τ) =
      PatternPerm.embeddingCount τ (PatternPerm.ofPerm hn ω) := by
  rw [meshCount_eq_card, PatternPerm.embeddingCount_eq_card]
  exact Fintype.card_congr (meshEmbeddingClassicalEquiv hn τ ω)

/-- Shading monotonicity for mesh counts: enlarging the shaded set cannot increase `meshCount`. -/
theorem meshCount_le_meshCount_of_subset {n : ℕ} {p q : MeshPattern}
    (hpat : p.pattern = q.pattern)
    (hsub : ∀ x y : Fin (q.pattern.size + 1), (x, y) ∈ q.shaded →
      (x.cast (congrArg (·.size + 1) hpat.symm),
        y.cast (congrArg (·.size + 1) hpat.symm)) ∈ p.shaded)
    (ω : Perm (Fin n)) : ω.meshCount p ≤ ω.meshCount q := by
  rw [meshCount_eq_card, meshCount_eq_card]
  exact Fintype.card_le_of_injective _ (MeshEmbedding.ofShadedSubset_injective hpat hsub)

theorem ContainsMesh.of_subset {n : ℕ} {p q : MeshPattern} (hpat : p.pattern = q.pattern)
    (hsub : ∀ x y : Fin (q.pattern.size + 1), (x, y) ∈ q.shaded →
      (x.cast (congrArg (·.size + 1) hpat.symm),
        y.cast (congrArg (·.size + 1) hpat.symm)) ∈ p.shaded)
    {ω : Perm (Fin n)} (hp : ω.ContainsMesh p) : ω.ContainsMesh q :=
  let ⟨f⟩ := hp; ⟨MeshEmbedding.ofShadedSubset hpat hsub f⟩

theorem AvoidsMesh.of_subset {n : ℕ} {p q : MeshPattern} (hpat : p.pattern = q.pattern)
    (hsub : ∀ x y : Fin (q.pattern.size + 1), (x, y) ∈ q.shaded →
      (x.cast (congrArg (·.size + 1) hpat.symm),
        y.cast (congrArg (·.size + 1) hpat.symm)) ∈ p.shaded)
    {ω : Perm (Fin n)} (hq : ω.AvoidsMesh q) : ω.AvoidsMesh p :=
  fun hp ↦ hq (hp.of_subset hpat hsub)

theorem meshCount_classical_le {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n)) :
    ω.meshCount p ≤ ω.meshCount (MeshPattern.classical p.pattern) :=
  meshCount_le_meshCount_of_subset (p := p) (q := MeshPattern.classical p.pattern) rfl
    (fun _ _ h ↦ False.elim (Finset.notMem_empty _ h)) ω

theorem ContainsMesh.containsPattern {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)}
    (h : ω.ContainsMesh p) : ω.ContainsPattern p.pattern :=
  (containsMesh_classical_iff p.pattern ω).mp
    (ContainsMesh.of_subset (p := p) (q := MeshPattern.classical p.pattern) rfl
      (fun _ _ hm ↦ False.elim (Finset.notMem_empty _ hm)) h)

theorem AvoidsPattern.avoidsMesh {n : ℕ} {ω : Perm (Fin n)} (p : MeshPattern)
    (h : ω.AvoidsPattern p.pattern) : ω.AvoidsMesh p := fun hc ↦ h hc.containsPattern

end MeshEmbeddings
end Equiv.Perm

namespace Combinatorics.MeshPattern

section ConcreteWitnesses

/-- Canonical length-`3` benchmark mesh pattern `p = (123, {(0, 0), (1, 2), (2, 1), (3, 1)})`. -/
@[expose] def example123Mesh : MeshPattern :=
  ofBoxes PatternPerm.perm123 [(0, 0), (1, 2), (2, 1), (3, 1)] (by decide)

theorem example123Mesh_def :
    example123Mesh = ofBoxes PatternPerm.perm123 [(0, 0), (1, 2), (2, 1), (3, 1)] (by decide) :=
  rfl

@[simp, grind =] theorem pattern_example123Mesh :
    example123Mesh.pattern = PatternPerm.perm123 := rfl

theorem meshCount_example123Mesh_perm23154 :
    (PatternPerm.ofList [2, 3, 1, 5, 4] (by decide) (by decide) (by decide)).perm.meshCount
      example123Mesh = 2 := by decide

theorem meshCount_example123Mesh_perm14325 :
    let ω := (PatternPerm.ofList [1, 4, 3, 2, 5] (by decide) (by decide) (by decide)).perm
    ω.meshCount (classical PatternPerm.perm123) = 3 ∧
      ω.meshCount example123Mesh = 0 ∧ ω.AvoidsMesh example123Mesh := by decide

theorem shading_separation_witnesses :
    let pSym := ofBoxes PatternPerm.perm123 [(0, 3), (3, 0)] (by decide)
    let pAnti := ofBoxes PatternPerm.perm123
      [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)] (by decide)
    (pSym.IsSymmetricShading ∧ ¬ pSym.IsMinusAntipodalShading) ∧
      (pAnti.IsMinusAntipodalShading ∧ ¬ pAnti.IsSymmetricShading) ∧
      (¬ example123Mesh.IsSymmetricShading ∧ ¬ example123Mesh.IsMinusAntipodalShading) := by
  decide

end ConcreteWitnesses
end Combinatorics.MeshPattern
