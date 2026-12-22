module

public import PaperLib.Combinatorics.PermutationPattern.MeshPattern.Distribution

/-!
# Dihedral Symmetries of Mesh Patterns and the Boxed-Corner Conjecture

Action of the dihedral group `D₄` (reversal, complement, reverse-complement, and inversion) on
unit grid boxes in `{0, ..., k}²`, mesh patterns `p = (τ, R)`, and host permutations in
`Equiv.Perm (Fin n)`, establishing group laws, shading-class invariance, box-coordinate
covariance, mesh-embedding bijections, distribution and generating-polynomial invariance,
reflection/diagonal joint-equidistribution criteria, and `BoxedCornerJointConjecture` (Lv and
Zhang, 2026) with its reverse-complement reduction and verification for `n ≤ 4`.

## Main declarations

- `Combinatorics.MeshPattern.reverseBoxEquiv`..`invBoxEquiv`, `reverse`..`inv`,
  `isSymmetricShading_inv_iff`..`isMinusAntipodalShading_revComplement_iff`.
- `Equiv.Perm.reverseOrderEmb`, `invOrderEmb`, `meshBox_reverseOrderEmb`..`meshBox_invOrderEmb`,
  `meshEmbeddingReverseEquiv`..`meshEmbeddingInvEquiv`, `meshCount_reverse`..`meshCount_inv`.
- `Combinatorics.MeshPattern.sameJointDist_reverse`..`jointGenPoly_inv`,
  `isJointEquidistributed_complement_of_shaded_eq`,
  `isJointEquidistributed_reverse_of_shaded_eq`,
  `isJointEquidistributed_revComplement_of_shaded_eq`,
  `isJointEquidistributed_of_complement_shaded`,
  `isJointEquidistributed_of_reverse_shaded`,
  `isJointEquidistributed_of_revComplement_shaded`,
  `isJointEquidistributed_inv_of_isSymmetricShading`, `BoxedCornerJointConjecture`,
  `boxedCornerJointConjecture_iff_lowerLeft`, `jointMeshCount_boxedCorner_le_four`.

## References

* Shuzhen Lv, Philip B. Zhang, *Joint equidistributions of mesh patterns 123 and 321 with
  symmetric and minus-antipodal shadings*, arXiv:2501.00357 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics.MeshPattern

private lemma mem_map_boxInvol {k : ℕ}
    (e : (Fin (k + 1) × Fin (k + 1)) ≃ (Fin (k + 1) × Fin (k + 1))) (he : ∀ b, e (e b) = b)
    (R : Finset (Fin (k + 1) × Fin (k + 1))) (b : Fin (k + 1) × Fin (k + 1)) :
    b ∈ R.map e.toEmbedding ↔ e b ∈ R :=
  Finset.mem_map.trans ⟨fun ⟨a, ha, h⟩ ↦ h ▸ (he a).symm ▸ ha, fun hb ↦ ⟨e b, hb, he b⟩⟩

private lemma invol_pred_iff {P : MeshPattern → Prop} {f : MeshPattern → MeshPattern}
    (hf : ∀ p, f (f p) = p) (h : ∀ {p}, P p → P (f p)) (p : MeshPattern) : P (f p) ↔ P p :=
  ⟨fun hp ↦ hf p ▸ h hp, h⟩

/-- Horizontal reflection `(x, y) ↦ (k - x, y)` on unit grid boxes in `{0, ..., k}²`. -/
@[expose] def reverseBoxEquiv (k : ℕ) :
    (Fin (k + 1) × Fin (k + 1)) ≃ (Fin (k + 1) × Fin (k + 1)) :=
  ⟨fun b ↦ (b.1.rev, b.2), fun b ↦ (b.1.rev, b.2), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩

/-- Vertical reflection `(x, y) ↦ (x, k - y)` on unit grid boxes in `{0, ..., k}²`. -/
@[expose] def complementBoxEquiv (k : ℕ) :
    (Fin (k + 1) × Fin (k + 1)) ≃ (Fin (k + 1) × Fin (k + 1)) :=
  ⟨fun b ↦ (b.1, b.2.rev), fun b ↦ (b.1, b.2.rev), fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩

/-- Half-turn rotation `(x, y) ↦ (k - x, k - y)` on unit grid boxes in `{0, ..., k}²`. -/
@[expose] def revComplementBoxEquiv (k : ℕ) :
    (Fin (k + 1) × Fin (k + 1)) ≃ (Fin (k + 1) × Fin (k + 1)) :=
  ⟨fun b ↦ (b.1.rev, b.2.rev), fun b ↦ (b.1.rev, b.2.rev),
    fun ⟨_, _⟩ ↦ by simp, fun ⟨_, _⟩ ↦ by simp⟩

/-- Diagonal transposition `(x, y) ↦ (y, x)` on unit grid boxes in `{0, ..., k}²`. -/
@[expose] def invBoxEquiv (k : ℕ) :
    (Fin (k + 1) × Fin (k + 1)) ≃ (Fin (k + 1) × Fin (k + 1)) :=
  Equiv.prodComm (Fin (k + 1)) (Fin (k + 1))

@[simp, grind =] theorem reverseBoxEquiv_apply (k : ℕ) (x y : Fin (k + 1)) :
    reverseBoxEquiv k (x, y) = (x.rev, y) := rfl

@[simp, grind =] theorem complementBoxEquiv_apply (k : ℕ) (x y : Fin (k + 1)) :
    complementBoxEquiv k (x, y) = (x, y.rev) := rfl

@[simp, grind =] theorem revComplementBoxEquiv_apply (k : ℕ) (x y : Fin (k + 1)) :
    revComplementBoxEquiv k (x, y) = (x.rev, y.rev) := rfl

@[simp, grind =] theorem invBoxEquiv_apply (k : ℕ) (x y : Fin (k + 1)) :
    invBoxEquiv k (x, y) = (y, x) := rfl

private lemma box_rev_rev (k : ℕ) (b : Fin (k + 1) × Fin (k + 1)) :
    reverseBoxEquiv k (reverseBoxEquiv k b) = b := (reverseBoxEquiv k).left_inv b

private lemma box_comp_comp (k : ℕ) (b : Fin (k + 1) × Fin (k + 1)) :
    complementBoxEquiv k (complementBoxEquiv k b) = b := (complementBoxEquiv k).left_inv b

private lemma box_rc_rc (k : ℕ) (b : Fin (k + 1) × Fin (k + 1)) :
    revComplementBoxEquiv k (revComplementBoxEquiv k b) = b :=
  (revComplementBoxEquiv k).left_inv b

private lemma box_inv_inv (k : ℕ) (b : Fin (k + 1) × Fin (k + 1)) :
    invBoxEquiv k (invBoxEquiv k b) = b := (invBoxEquiv k).left_inv b

/-- Reversal `p^r = (τ^r, R^r)` of a mesh pattern `p = (τ, R)`. -/
@[expose] def reverse (p : MeshPattern) : MeshPattern :=
  ⟨p.pattern.reverse, p.shaded.map (reverseBoxEquiv p.pattern.size).toEmbedding⟩

/-- Complement `p^c = (τ^c, R^c)` of a mesh pattern `p = (τ, R)`. -/
@[expose] def complement (p : MeshPattern) : MeshPattern :=
  ⟨p.pattern.complement, p.shaded.map (complementBoxEquiv p.pattern.size).toEmbedding⟩

/-- Reverse-complement `p^{rc} = (p^r)^c = (τ^{rc}, R^{rc})` of a mesh pattern `p = (τ, R)`. -/
@[expose] def revComplement (p : MeshPattern) : MeshPattern := p.reverse.complement

/-- Inverse `p^i = (τ⁻¹, R^i)` of a mesh pattern `p = (τ, R)`. -/
@[expose] def inv (p : MeshPattern) : MeshPattern :=
  ⟨p.pattern.inv, p.shaded.map (invBoxEquiv p.pattern.size).toEmbedding⟩

section DihedralTransforms
variable (p : MeshPattern)

theorem reverse_def :
    p.reverse = ⟨p.pattern.reverse, p.shaded.map (reverseBoxEquiv p.pattern.size).toEmbedding⟩ :=
  rfl

theorem complement_def : p.complement =
    ⟨p.pattern.complement, p.shaded.map (complementBoxEquiv p.pattern.size).toEmbedding⟩ := rfl

theorem revComplement_def : p.revComplement = p.reverse.complement := rfl

theorem inv_def :
    p.inv = ⟨p.pattern.inv, p.shaded.map (invBoxEquiv p.pattern.size).toEmbedding⟩ := rfl

@[simp, grind =] theorem pattern_reverse : p.reverse.pattern = p.pattern.reverse := rfl

@[simp, grind =] theorem pattern_complement : p.complement.pattern = p.pattern.complement := rfl

@[simp, grind =] theorem pattern_revComplement :
    p.revComplement.pattern = p.pattern.revComplement := rfl

@[simp, grind =] theorem pattern_inv : p.inv.pattern = p.pattern.inv := rfl

theorem shaded_revComplement :
    p.revComplement.shaded = p.shaded.map (revComplementBoxEquiv p.pattern.size).toEmbedding := by
  change (p.shaded.map (reverseBoxEquiv p.pattern.size).toEmbedding).map
    (complementBoxEquiv p.pattern.size).toEmbedding = _
  rw [Finset.map_map]; rfl

@[simp, grind =] theorem mem_shaded_reverse
    (b : Fin (p.reverse.pattern.size + 1) × Fin (p.reverse.pattern.size + 1)) :
    b ∈ p.reverse.shaded ↔
      reverseBoxEquiv p.pattern.size (b.1.cast (by simp), b.2.cast (by simp)) ∈ p.shaded :=
  mem_map_boxInvol (reverseBoxEquiv p.pattern.size) (box_rev_rev _) p.shaded b

@[simp, grind =] theorem mem_shaded_complement
    (b : Fin (p.complement.pattern.size + 1) × Fin (p.complement.pattern.size + 1)) :
    b ∈ p.complement.shaded ↔
      complementBoxEquiv p.pattern.size (b.1.cast (by simp), b.2.cast (by simp)) ∈ p.shaded :=
  mem_map_boxInvol (complementBoxEquiv p.pattern.size) (box_comp_comp _) p.shaded b

@[simp, grind =] theorem mem_shaded_revComplement
    (b : Fin (p.revComplement.pattern.size + 1) × Fin (p.revComplement.pattern.size + 1)) :
    b ∈ p.revComplement.shaded ↔
      revComplementBoxEquiv p.pattern.size (b.1.cast (by simp), b.2.cast (by simp)) ∈
        p.shaded := by
  let b' : Fin (p.pattern.size + 1) × Fin (p.pattern.size + 1) := b
  change b' ∈ (p.shaded.map (reverseBoxEquiv p.pattern.size).toEmbedding).map
    (complementBoxEquiv p.pattern.size).toEmbedding ↔ _
  rw [Finset.map_map]
  exact mem_map_boxInvol (revComplementBoxEquiv p.pattern.size) (box_rc_rc _) p.shaded b'

@[simp, grind =] theorem mem_shaded_inv
    (b : Fin (p.inv.pattern.size + 1) × Fin (p.inv.pattern.size + 1)) :
    b ∈ p.inv.shaded ↔
      invBoxEquiv p.pattern.size (b.1.cast (by simp), b.2.cast (by simp)) ∈ p.shaded :=
  mem_map_boxInvol (invBoxEquiv p.pattern.size) (box_inv_inv _) p.shaded b

private lemma eq_of_boxInvol_invol {p₁ p₂ : MeshPattern} (hpat : p₁.pattern = p₂.pattern)
    (e : (Fin (p₂.pattern.size + 1) × Fin (p₂.pattern.size + 1)) ≃
      (Fin (p₂.pattern.size + 1) × Fin (p₂.pattern.size + 1))) (he : ∀ b, e (e b) = b)
    (hsh : ∀ b : Fin (p₂.pattern.size + 1) × Fin (p₂.pattern.size + 1),
      (b.1.cast (congrArg (·.size + 1) hpat.symm),
        b.2.cast (congrArg (·.size + 1) hpat.symm)) ∈ p₁.shaded ↔
        b ∈ (p₂.shaded.map e.toEmbedding).map e.toEmbedding) : p₁ = p₂ :=
  eq_of_pattern_eq hpat fun x y ↦ by
    let b : Fin (p₂.pattern.size + 1) × Fin (p₂.pattern.size + 1) :=
      (x.cast (congrArg (·.size + 1) hpat), y.cast (congrArg (·.size + 1) hpat))
    exact (hsh b).trans ((mem_map_boxInvol e he _ b).trans
      ((mem_map_boxInvol e he _ (e b)).trans (by rw [he])))

@[simp, grind =] theorem reverse_reverse : p.reverse.reverse = p :=
  eq_of_boxInvol_invol (PatternPerm.reverse_reverse p.pattern) (reverseBoxEquiv p.pattern.size)
    (box_rev_rev _) fun _ ↦ Iff.rfl

@[simp, grind =] theorem complement_complement : p.complement.complement = p :=
  eq_of_boxInvol_invol (PatternPerm.complement_complement p.pattern)
    (complementBoxEquiv p.pattern.size) (box_comp_comp _) fun _ ↦ Iff.rfl

theorem reverse_complement : p.reverse.complement = p.complement.reverse :=
  eq_of_pattern_eq (PatternPerm.reverse_complement p.pattern) fun x y ↦ by
    let k := p.pattern.size; let b : Fin (k + 1) × Fin (k + 1) := (x, y)
    change b ∈ (p.shaded.map (reverseBoxEquiv k).toEmbedding).map
      (complementBoxEquiv k).toEmbedding ↔
      b ∈ (p.shaded.map (complementBoxEquiv k).toEmbedding).map (reverseBoxEquiv k).toEmbedding
    rw [Finset.map_map, Finset.map_map]; rfl

@[simp, grind =] theorem revComplement_revComplement : p.revComplement.revComplement = p := by
  rw [revComplement_def, revComplement_def, reverse_complement, complement_complement,
    reverse_reverse]

@[simp, grind =] theorem inv_inv : p.inv.inv = p :=
  eq_of_boxInvol_invol (PatternPerm.inv_inv p.pattern) (invBoxEquiv p.pattern.size)
    (box_inv_inv _) fun _ ↦ Iff.rfl

theorem inv_reverse : p.reverse.inv = p.inv.complement :=
  eq_of_pattern_eq (PatternPerm.inv_reverse p.pattern) fun x y ↦ by
    let k := p.pattern.size; let b : Fin (k + 1) × Fin (k + 1) := (x, y)
    change b ∈ (p.shaded.map (reverseBoxEquiv k).toEmbedding).map (invBoxEquiv k).toEmbedding ↔
      b ∈ (p.shaded.map (invBoxEquiv k).toEmbedding).map (complementBoxEquiv k).toEmbedding
    rw [Finset.map_map, Finset.map_map]; rfl

theorem inv_complement : p.complement.inv = p.inv.reverse := by
  have h := congrArg inv (inv_reverse p.inv); rw [inv_inv, inv_inv] at h; exact h.symm

theorem inv_revComplement : p.revComplement.inv = p.inv.revComplement := by
  rw [revComplement_def, inv_complement, inv_reverse, ← reverse_complement, ← revComplement_def]

@[simp, grind =] theorem reverse_classical (τ : PatternPerm) :
    (classical τ).reverse = classical τ.reverse := congrArg (mk τ.reverse) (Finset.map_empty _)

@[simp, grind =] theorem complement_classical (τ : PatternPerm) :
    (classical τ).complement = classical τ.complement :=
  congrArg (mk τ.complement) (Finset.map_empty _)

@[simp, grind =] theorem revComplement_classical (τ : PatternPerm) :
    (classical τ).revComplement = classical τ.revComplement := by
  rw [revComplement_def, reverse_classical, complement_classical, ← PatternPerm.revComplement_def]

@[simp, grind =] theorem inv_classical (τ : PatternPerm) :
    (classical τ).inv = classical τ.inv := congrArg (mk τ.inv) (Finset.map_empty _)

theorem isSymmetricShading_iff_shaded_inv : p.IsSymmetricShading ↔ p.inv.shaded = p.shaded := by
  change p.IsSymmetricShading ↔ p.shaded.map (invBoxEquiv p.pattern.size).toEmbedding = p.shaded
  refine ⟨fun hp ↦ ?_, fun heq ↦ ?_⟩
  · ext ⟨x, y⟩; simp only [Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨a, ha, h⟩ ↦ by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hp a.1 a.2 ha,
      fun hxy ↦ ⟨(y, x), hp x y hxy, rfl⟩⟩
  · rw [isSymmetricShading_def]; intro x y hxy; exact heq ▸ Finset.mem_map.mpr ⟨(x, y), hxy, rfl⟩

theorem inv_eq_self_of_isSymmetricShading {q : MeshPattern} (hpat : q.pattern.inv = q.pattern)
    (hsym : q.IsSymmetricShading) : q.inv = q :=
  eq_of_pattern_eq hpat fun _ _ ↦ by
    simp only [mem_shaded_inv, invBoxEquiv_apply]; exact hsym.mem_comm.symm

@[simp, grind =] theorem isSymmetricShading_inv_iff :
    p.inv.IsSymmetricShading ↔ p.IsSymmetricShading :=
  invol_pred_iff inv_inv (fun hp x y hxy ↦ by
    simp only [mem_shaded_inv, invBoxEquiv_apply] at hxy ⊢; exact hp (y.cast _) (x.cast _) hxy) p

@[simp, grind =] theorem isSymmetricShading_revComplement_iff :
    p.revComplement.IsSymmetricShading ↔ p.IsSymmetricShading :=
  invol_pred_iff revComplement_revComplement (fun hp x y hxy ↦ by
    simp only [mem_shaded_revComplement, revComplementBoxEquiv_apply] at hxy ⊢
    exact hp (x.cast _).rev (y.cast _).rev hxy) p

theorem isSymmetricShading_reverse_iff_complement :
    p.reverse.IsSymmetricShading ↔ p.complement.IsSymmetricShading := by
  rw [← isSymmetricShading_revComplement_iff p.reverse, revComplement_def, reverse_reverse]

@[simp, grind =] theorem isMinusAntipodalShading_inv_iff :
    p.inv.IsMinusAntipodalShading ↔ p.IsMinusAntipodalShading :=
  invol_pred_iff inv_inv (fun hp x y hne ↦ by
    simp only [mem_shaded_inv, invBoxEquiv_apply]
    exact hp (y.cast _) (x.cast _) fun h ↦ hne (Fin.cast_injective _ h).symm) p

@[simp, grind =] theorem isMinusAntipodalShading_revComplement_iff :
    p.revComplement.IsMinusAntipodalShading ↔ p.IsMinusAntipodalShading :=
  invol_pred_iff revComplement_revComplement (fun hp x y hne ↦ by
    simp only [mem_shaded_revComplement, revComplementBoxEquiv_apply]
    exact hp (x.cast _).rev (y.cast _).rev
      (Fin.rev_injective.ne fun h ↦ hne (Fin.cast_injective _ h))) p

theorem isMinusAntipodalShading_reverse_iff_complement :
    p.reverse.IsMinusAntipodalShading ↔ p.complement.IsMinusAntipodalShading := by
  rw [← isMinusAntipodalShading_revComplement_iff p.reverse, revComplement_def, reverse_reverse]

end DihedralTransforms
end Combinatorics.MeshPattern

namespace Equiv.Perm
open Combinatorics

private lemma card_filter_add_not {k : ℕ} (P : Fin k → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card + (Finset.univ.filter fun t : Fin k ↦ ¬ P t).card = k := by
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_filter_add_card_filter_not P (s := (Finset.univ : Finset (Fin k)))

/-- Reversed order-embedding `e^r : Fin k ↪o Fin n` sending `t ↦ (e t.rev).rev`. -/
def reverseOrderEmb {k n : ℕ} (e : Fin k ↪o Fin n) : Fin k ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun t ↦ (e t.rev).rev) fun _ _ h ↦
    Fin.rev_lt_rev.mpr (e.strictMono (Fin.rev_lt_rev.mpr h))

@[simp, grind =] theorem reverseOrderEmb_apply {k n : ℕ} (e : Fin k ↪o Fin n) (t : Fin k) :
    reverseOrderEmb e t = (e t.rev).rev := by rfl

@[simp, grind =] theorem reverseOrderEmb_reverseOrderEmb {k n : ℕ} (e : Fin k ↪o Fin n) :
    reverseOrderEmb (reverseOrderEmb e) = e := by ext t; simp

@[grind =] theorem mem_map_reverseOrderEmb_iff {k n : ℕ} (e : Fin k ↪o Fin n) (q : Fin n) :
    q ∈ Finset.univ.map (reverseOrderEmb e).toEmbedding ↔
      q.rev ∈ Finset.univ.map e.toEmbedding := by
  simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, reverseOrderEmb_apply,
    true_and]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t.rev, by simpa using congrArg Fin.rev ht⟩,
    fun ⟨u, hu⟩ ↦ ⟨u.rev, by simp [hu]⟩⟩

theorem meshBoxX_reverseOrderEmb {k n : ℕ} (e : Fin k ↪o Fin n) {q : Fin n}
    (hq : q ∉ Finset.univ.map e.toEmbedding) :
    meshBoxX (reverseOrderEmb e) q.rev = (meshBoxX e q).rev := by
  refine Fin.ext ?_; rw [val_meshBoxX, Fin.val_rev, val_meshBoxX]
  have hbij : (Finset.univ.filter fun t : Fin k ↦ reverseOrderEmb e t < q.rev).card =
      (Finset.univ.filter fun u : Fin k ↦ ¬ e u < q).card :=
    Finset.card_bij (fun t _ ↦ t.rev)
      (fun _ ht ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, reverseOrderEmb_apply, Fin.rev_lt_rev,
          true_and] at ht ⊢; exact not_lt_of_gt ht)
      (fun _ _ _ _ h ↦ Fin.rev_injective h) fun u hu ↦ ⟨u.rev, by
        simp only [Finset.mem_filter, Finset.mem_univ, reverseOrderEmb_apply, Fin.rev_rev,
          Fin.rev_lt_rev, true_and] at hu ⊢
        exact lt_of_le_of_ne (not_lt.mp hu)
          fun heq ↦ hq (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, heq.symm⟩), Fin.rev_rev u⟩
  have hsum := card_filter_add_not (fun u : Fin k ↦ e u < q); omega

theorem meshBoxY_reverseOrderEmb {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) (q : Fin n) :
    meshBoxY (reverseOrderEmb e) (ω * Fin.revPerm) q.rev = meshBoxY e ω q := by
  refine Fin.ext ?_; rw [val_meshBoxY, val_meshBoxY]
  exact Finset.card_bij (fun t _ ↦ t.rev) (fun _ ht ↦ by simpa [reverseOrderEmb_apply] using ht)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) fun u hu ↦
      ⟨u.rev, by simpa [reverseOrderEmb_apply] using hu, Fin.rev_rev u⟩

theorem meshBox_reverseOrderEmb {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) {q : Fin n}
    (hq : q ∉ Finset.univ.map e.toEmbedding) :
    meshBox (reverseOrderEmb e) (ω * Fin.revPerm) q.rev =
      MeshPattern.reverseBoxEquiv k (meshBox e ω q) := by
  rw [meshBox_def, meshBox_def, MeshPattern.reverseBoxEquiv_apply, meshBoxX_reverseOrderEmb e hq,
    meshBoxY_reverseOrderEmb]

theorem meshBoxY_revPerm_mul {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) {q : Fin n}
    (hq : q ∉ Finset.univ.map e.toEmbedding) :
    meshBoxY e (Fin.revPerm * ω) q = (meshBoxY e ω q).rev := by
  refine Fin.ext ?_; rw [val_meshBoxY, Fin.val_rev, val_meshBoxY]
  have hfilt : (Finset.univ.filter fun t : Fin k ↦
        ((Fin.revPerm : Perm (Fin n)) * ω) (e t) < ((Fin.revPerm : Perm (Fin n)) * ω) q) =
      (Finset.univ.filter fun t : Fin k ↦ ¬ ω (e t) < ω q) := by
    ext t; simp only [Finset.mem_filter, Finset.mem_univ, Perm.mul_apply, Fin.revPerm_apply,
      Fin.rev_lt_rev, true_and]
    exact ⟨not_lt_of_gt, fun h ↦ lt_of_le_of_ne (not_lt.mp h) fun heq ↦
      hq (Finset.mem_map.mpr ⟨t, Finset.mem_univ t, (ω.injective heq).symm⟩)⟩
  have hsum := card_filter_add_not (fun t : Fin k ↦ ω (e t) < ω q); rw [hfilt]; omega

theorem meshBox_revPerm_mul {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) {q : Fin n}
    (hq : q ∉ Finset.univ.map e.toEmbedding) :
    meshBox e (Fin.revPerm * ω) q = MeshPattern.complementBoxEquiv k (meshBox e ω q) := by
  rw [meshBox_def, meshBox_def, MeshPattern.complementBoxEquiv_apply, meshBoxY_revPerm_mul e ω hq]

theorem meshBox_revComplement {k n : ℕ} (e : Fin k ↪o Fin n) (ω : Perm (Fin n)) {q : Fin n}
    (hq : q ∉ Finset.univ.map e.toEmbedding) :
    meshBox (reverseOrderEmb e) (Fin.revPerm * ω * Fin.revPerm) q.rev =
      MeshPattern.revComplementBoxEquiv k (meshBox e ω q) := by
  rw [meshBox_reverseOrderEmb e (Fin.revPerm * ω) hq, meshBox_revPerm_mul e ω hq]
  cases meshBox e ω q; rfl

/-- Inverse order-embedding `e^i : Fin τ.size ↪o Fin n` sending `r ↦ ω (e (τ.perm.symm r))`. -/
def invOrderEmb {n : ℕ} {τ : PatternPerm} (e : Fin τ.size ↪o Fin n) (ω : Perm (Fin n))
    (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm) : Fin τ.size ↪o Fin n :=
  OrderEmbedding.ofStrictMono (fun r ↦ ω (e (τ.perm.symm r))) fun r₁ r₂ hr ↦
    ((isOrderIsomorphic_def _ _).mp hiso (τ.perm.symm r₁) (τ.perm.symm r₂)).mpr
      (by simpa only [Equiv.apply_symm_apply] using hr)

@[simp, grind =] theorem invOrderEmb_apply {n : ℕ} {τ : PatternPerm} (e : Fin τ.size ↪o Fin n)
    (ω : Perm (Fin n)) (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm) (r : Fin τ.size) :
    invOrderEmb e ω hiso r = ω (e (τ.perm.symm r)) := by rfl

@[grind =] theorem mem_map_invOrderEmb_iff {n : ℕ} {τ : PatternPerm}
    (e : Fin τ.size ↪o Fin n) (ω : Perm (Fin n))
    (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm) (q : Fin n) :
    q ∈ Finset.univ.map (invOrderEmb e ω hiso).toEmbedding ↔
      ω⁻¹ q ∈ Finset.univ.map e.toEmbedding := by
  simp only [Finset.mem_map, Finset.mem_univ, RelEmbedding.coe_toEmbedding, invOrderEmb_apply,
    true_and]
  exact ⟨fun ⟨r, hr⟩ ↦ ⟨τ.perm.symm r, by rw [← hr]; exact (ω.symm_apply_apply _).symm⟩,
    fun ⟨t, ht⟩ ↦ ⟨τ.perm t, by rw [Equiv.symm_apply_apply, ht]; exact ω.apply_symm_apply q⟩⟩

theorem isOrderIsomorphic_inv_invOrderEmb {n : ℕ} {τ : PatternPerm} (e : Fin τ.size ↪o Fin n)
    (ω : Perm (Fin n)) (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm) :
    IsOrderIsomorphic (fun r : Fin τ.inv.size ↦ ω⁻¹ (invOrderEmb e ω hiso r)) τ.inv.perm := by
  rw [isOrderIsomorphic_def]; intro r₁ r₂
  let r₁' : Fin τ.size := r₁; let r₂' : Fin τ.size := r₂
  change ω.symm (ω (e (τ.perm.symm r₁'))) < ω.symm (ω (e (τ.perm.symm r₂'))) ↔
    τ.perm.symm r₁' < τ.perm.symm r₂'
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]; exact e.lt_iff_lt

private lemma card_filter_perm_symm {k : ℕ} (σ : Perm (Fin k)) (P : Fin k → Prop)
    [DecidablePred P] :
    (Finset.univ.filter fun r : Fin k ↦ P (σ.symm r)).card = (Finset.univ.filter P).card :=
  Finset.card_bij (fun r _ ↦ σ.symm r)
    (fun _ hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩)
    (fun _ _ _ _ h ↦ σ.symm.injective h) fun t ht ↦
      ⟨σ t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [Equiv.symm_apply_apply] using (Finset.mem_filter.mp ht).2⟩,
        σ.symm_apply_apply t⟩

@[simp, grind =] theorem meshBox_invOrderEmb {n : ℕ} {τ : PatternPerm} (e : Fin τ.size ↪o Fin n)
    (ω : Perm (Fin n)) (hiso : IsOrderIsomorphic (fun i ↦ ω (e i)) τ.perm) (q : Fin n) :
    meshBox (invOrderEmb e ω hiso) ω⁻¹ (ω q) =
      MeshPattern.invBoxEquiv τ.size (meshBox e ω q) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · rw [fst_meshBox, MeshPattern.invBoxEquiv_apply, snd_meshBox, val_meshBoxX, val_meshBoxY]
    exact card_filter_perm_symm τ.perm (fun t ↦ ω (e t) < ω q)
  · rw [snd_meshBox, MeshPattern.invBoxEquiv_apply, fst_meshBox, val_meshBoxY, val_meshBoxX]
    simpa only [invOrderEmb_apply, Perm.inv_def, Equiv.symm_apply_apply] using
      card_filter_perm_symm τ.perm (fun t ↦ e t < q)

private def toReverseEmb {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)}
    (f : MeshEmbedding p ω) : MeshEmbedding p.reverse (ω * Fin.revPerm) where
  toOrderEmbedding := reverseOrderEmb (k := p.pattern.size) f.toOrderEmbedding
  orderIso_values := (isOrderIsomorphic_def _ _).mpr fun i j ↦ by
    let i' : Fin p.pattern.size := i; let j' : Fin p.pattern.size := j
    change (ω * Fin.revPerm : Perm (Fin n)) (reverseOrderEmb f.toOrderEmbedding i') <
      (ω * Fin.revPerm : Perm (Fin n)) (reverseOrderEmb f.toOrderEmbedding j') ↔
      p.pattern.perm i'.rev < p.pattern.perm j'.rev
    simp only [reverseOrderEmb_apply, Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev]
    exact f.apply_lt_iff i'.rev j'.rev
  avoids_shaded q hq := by
    have hq' := mt (mem_map_reverseOrderEmb_iff f.toOrderEmbedding q).mpr hq
    change meshBox (reverseOrderEmb f.toOrderEmbedding) (ω * Fin.revPerm) q ∉
      p.shaded.map (MeshPattern.reverseBoxEquiv p.pattern.size).toEmbedding
    rw [← Fin.rev_rev q, meshBox_reverseOrderEmb f.toOrderEmbedding ω hq', Finset.mem_map]
    rintro ⟨a, ha, heq⟩
    exact f.avoids_shaded q.rev hq' ((MeshPattern.reverseBoxEquiv _).injective heq ▸ ha)

private def toComplementEmb {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)}
    (f : MeshEmbedding p ω) : MeshEmbedding p.complement (Fin.revPerm * ω) where
  toOrderEmbedding := f.toOrderEmbedding
  orderIso_values := (isOrderIsomorphic_def _ _).mpr fun i j ↦ by
    let i' : Fin p.pattern.size := i; let j' : Fin p.pattern.size := j
    change (ω (f i')).rev < (ω (f j')).rev ↔ (p.pattern.perm i').rev < (p.pattern.perm j').rev
    rw [Fin.rev_lt_rev, Fin.rev_lt_rev]; exact f.apply_lt_iff j' i'
  avoids_shaded q hq := by
    have hq' : q ∉ Finset.univ.map f.toOrderEmbedding.toEmbedding := hq
    change meshBox f.toOrderEmbedding (Fin.revPerm * ω) q ∉
      p.shaded.map (MeshPattern.complementBoxEquiv p.pattern.size).toEmbedding
    rw [meshBox_revPerm_mul f.toOrderEmbedding ω hq', Finset.mem_map]; rintro ⟨a, ha, heq⟩
    exact f.avoids_shaded q hq' ((MeshPattern.complementBoxEquiv _).injective heq ▸ ha)

private def toInvEmb {n : ℕ} {p : MeshPattern} {ω : Perm (Fin n)}
    (f : MeshEmbedding p ω) : MeshEmbedding p.inv ω⁻¹ where
  toOrderEmbedding := invOrderEmb (τ := p.pattern) f.toOrderEmbedding ω f.orderIso_values
  orderIso_values :=
    isOrderIsomorphic_inv_invOrderEmb (τ := p.pattern) f.toOrderEmbedding ω f.orderIso_values
  avoids_shaded q hq := by
    have hq' := mt (mem_map_invOrderEmb_iff f.toOrderEmbedding ω f.orderIso_values q).mpr hq
    change meshBox (invOrderEmb (τ := p.pattern) f.toOrderEmbedding ω f.orderIso_values) ω⁻¹ q ∉
      p.shaded.map (MeshPattern.invBoxEquiv p.pattern.size).toEmbedding
    have hbox := (congrArg
        (meshBox (invOrderEmb (τ := p.pattern) f.toOrderEmbedding ω f.orderIso_values) ω⁻¹)
        (ω.apply_symm_apply q).symm).trans
      (meshBox_invOrderEmb f.toOrderEmbedding ω f.orderIso_values (ω⁻¹ q))
    rw [hbox, Finset.mem_map]; rintro ⟨a, ha, heq⟩
    exact f.avoids_shaded (ω⁻¹ q) hq' ((MeshPattern.invBoxEquiv _).injective heq ▸ ha)

private def castMeshEmb {n : ℕ} {p₁ p₂ : MeshPattern} {ω₁ ω₂ : Perm (Fin n)}
    (hp : p₁ = p₂) (hω : ω₁ = ω₂) (f : MeshEmbedding p₁ ω₁) (e : Fin p₂.pattern.size ↪o Fin n)
    (he : ∀ i : Fin p₁.pattern.size, e (i.cast (congrArg (·.pattern.size) hp)) = f i) :
    MeshEmbedding p₂ ω₂ where
  toOrderEmbedding := e
  orderIso_values := by
    subst hp; subst hω; rw [show e = f.toOrderEmbedding from DFunLike.ext _ _ he]
    exact f.orderIso_values
  avoids_shaded := by
    subst hp; subst hω; rw [show e = f.toOrderEmbedding from DFunLike.ext _ _ he]
    exact f.avoids_shaded

section DihedralEmbeddingBijections
variable {n : ℕ} (p : MeshPattern) (ω : Perm (Fin n))
/-- Canonical bijection between mesh embeddings of `(p, ω)` and `(p.reverse, ω * Fin.revPerm)`. -/
def meshEmbeddingReverseEquiv :
    MeshEmbedding p ω ≃ MeshEmbedding p.reverse (ω * Fin.revPerm) where
  toFun := toReverseEmb
  invFun g := castMeshEmb (MeshPattern.reverse_reverse p) (by ext x; simp) (toReverseEmb g)
    (reverseOrderEmb (k := p.reverse.pattern.size) g.toOrderEmbedding) fun _ ↦ rfl
  left_inv f := MeshEmbedding.ext fun i ↦ by change ((f i.rev.rev).rev).rev = f i; simp
  right_inv g := MeshEmbedding.ext fun i ↦ by
    let i' : Fin p.reverse.pattern.size := i
    change (g i'.rev.rev).rev.rev = g i'; rw [Fin.rev_rev, Fin.rev_rev]

@[grind =] theorem meshEmbeddingReverseEquiv_apply (f : MeshEmbedding p ω)
    (i : Fin p.pattern.size) : meshEmbeddingReverseEquiv p ω f i = (f i.rev).rev := by rfl

/-- Canonical bijection between mesh embeddings of `(p, ω)` and
`(p.complement, Fin.revPerm * ω)`. -/
def meshEmbeddingComplementEquiv :
    MeshEmbedding p ω ≃ MeshEmbedding p.complement (Fin.revPerm * ω) where
  toFun := toComplementEmb
  invFun g := castMeshEmb (MeshPattern.complement_complement p) (by ext x; simp)
    (toComplementEmb g) g.toOrderEmbedding fun _ ↦ rfl
  left_inv _ := MeshEmbedding.ext fun _ ↦ rfl
  right_inv _ := MeshEmbedding.ext fun _ ↦ rfl

@[grind =] theorem meshEmbeddingComplementEquiv_apply (f : MeshEmbedding p ω)
    (i : Fin p.pattern.size) : meshEmbeddingComplementEquiv p ω f i = f i := by rfl

/-- Canonical bijection between mesh embeddings of `(p, ω)` and
`(p.revComplement, Fin.revPerm * ω * Fin.revPerm)`. -/
def meshEmbeddingRevComplementEquiv :
    MeshEmbedding p ω ≃ MeshEmbedding p.revComplement (Fin.revPerm * ω * Fin.revPerm) where
  toFun f := castMeshEmb rfl (mul_assoc Fin.revPerm ω Fin.revPerm).symm
    (toComplementEmb (toReverseEmb f))
    (reverseOrderEmb (k := p.pattern.size) f.toOrderEmbedding) fun _ ↦ rfl
  invFun g := castMeshEmb (MeshPattern.revComplement_revComplement p) (by ext x; simp)
    (toComplementEmb (toReverseEmb g))
    (reverseOrderEmb (k := p.revComplement.pattern.size) g.toOrderEmbedding) fun _ ↦ rfl
  left_inv f := MeshEmbedding.ext fun i ↦ by change ((f i.rev.rev).rev).rev = f i; simp
  right_inv g := MeshEmbedding.ext fun i ↦ by
    let i' : Fin p.revComplement.pattern.size := i
    change (g i'.rev.rev).rev.rev = g i'; rw [Fin.rev_rev, Fin.rev_rev]

@[grind =] theorem meshEmbeddingRevComplementEquiv_apply (f : MeshEmbedding p ω)
    (i : Fin p.pattern.size) : meshEmbeddingRevComplementEquiv p ω f i = (f i.rev).rev := by rfl

/-- Canonical bijection between mesh embeddings of `(p, ω)` and `(p.inv, ω⁻¹)`. -/
def meshEmbeddingInvEquiv : MeshEmbedding p ω ≃ MeshEmbedding p.inv ω⁻¹ where
  toFun := toInvEmb
  invFun g := castMeshEmb (MeshPattern.inv_inv p) (inv_inv ω) (toInvEmb g)
    (invOrderEmb (τ := p.inv.pattern) g.toOrderEmbedding ω⁻¹ g.orderIso_values) fun _ ↦ rfl
  left_inv f := MeshEmbedding.ext fun i ↦ by
    change ω.symm (ω (f (p.pattern.perm.symm (p.pattern.perm i)))) = f i
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  right_inv g := MeshEmbedding.ext fun r ↦ by
    let r' : Fin p.pattern.size := r
    change ω (ω.symm (g (p.pattern.perm (p.pattern.perm.symm r')))) = g r'
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

@[grind =] theorem meshEmbeddingInvEquiv_apply (f : MeshEmbedding p ω) (r : Fin p.pattern.size) :
    meshEmbeddingInvEquiv p ω f r = ω (f (p.pattern.perm.symm r)) := by rfl

@[simp, grind =] theorem meshCount_reverse :
    (ω * Fin.revPerm).meshCount p.reverse = ω.meshCount p :=
  (Fintype.card_congr (meshEmbeddingReverseEquiv p ω)).symm

@[simp, grind =] theorem meshCount_complement :
    (Fin.revPerm * ω).meshCount p.complement = ω.meshCount p :=
  (Fintype.card_congr (meshEmbeddingComplementEquiv p ω)).symm

@[simp, grind =] theorem meshCount_revComplement :
    (Fin.revPerm * ω * Fin.revPerm).meshCount p.revComplement = ω.meshCount p :=
  (Fintype.card_congr (meshEmbeddingRevComplementEquiv p ω)).symm

@[simp, grind =] theorem meshCount_inv : ω⁻¹.meshCount p.inv = ω.meshCount p :=
  (Fintype.card_congr (meshEmbeddingInvEquiv p ω)).symm

@[simp, grind =] theorem containsMesh_reverse_iff :
    (ω * Fin.revPerm).ContainsMesh p.reverse ↔ ω.ContainsMesh p :=
  (meshEmbeddingReverseEquiv p ω).nonempty_congr.symm

@[simp, grind =] theorem containsMesh_complement_iff :
    (Fin.revPerm * ω).ContainsMesh p.complement ↔ ω.ContainsMesh p :=
  (meshEmbeddingComplementEquiv p ω).nonempty_congr.symm

@[simp, grind =] theorem containsMesh_revComplement_iff :
    (Fin.revPerm * ω * Fin.revPerm).ContainsMesh p.revComplement ↔ ω.ContainsMesh p :=
  (meshEmbeddingRevComplementEquiv p ω).nonempty_congr.symm

@[simp, grind =] theorem containsMesh_inv_iff : ω⁻¹.ContainsMesh p.inv ↔ ω.ContainsMesh p :=
  (meshEmbeddingInvEquiv p ω).nonempty_congr.symm

@[grind =] theorem avoidsMesh_reverse_iff :
    (ω * Fin.revPerm).AvoidsMesh p.reverse ↔ ω.AvoidsMesh p :=
  not_congr (containsMesh_reverse_iff p ω)

@[grind =] theorem avoidsMesh_complement_iff :
    (Fin.revPerm * ω).AvoidsMesh p.complement ↔ ω.AvoidsMesh p :=
  not_congr (containsMesh_complement_iff p ω)

@[grind =] theorem avoidsMesh_revComplement_iff :
    (Fin.revPerm * ω * Fin.revPerm).AvoidsMesh p.revComplement ↔ ω.AvoidsMesh p :=
  not_congr (containsMesh_revComplement_iff p ω)

@[grind =] theorem avoidsMesh_inv_iff : ω⁻¹.AvoidsMesh p.inv ↔ ω.AvoidsMesh p :=
  not_congr (containsMesh_inv_iff p ω)

end DihedralEmbeddingBijections
end Equiv.Perm

namespace Combinatorics.MeshPattern

private def reverseHostPerm (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  Function.Involutive.toPerm (fun ω : Equiv.Perm (Fin n) ↦ ω * Fin.revPerm) fun ω ↦ by ext x; simp

private def complementHostPerm (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  Function.Involutive.toPerm (fun ω : Equiv.Perm (Fin n) ↦ Fin.revPerm * ω) fun ω ↦ by ext x; simp

private def revComplementHostPerm (n : ℕ) : Equiv.Perm (Equiv.Perm (Fin n)) :=
  Function.Involutive.toPerm (fun ω : Equiv.Perm (Fin n) ↦ Fin.revPerm * ω * Fin.revPerm)
    fun ω ↦ by ext x; simp

section DihedralDistributions
variable (p q : MeshPattern)

theorem sameJointDist_reverse : SameJointDist p q p.reverse q.reverse :=
  sameJointDist_of_equiv reverseHostPerm
    (fun _ ω ↦ Equiv.Perm.meshCount_reverse p ω) (fun _ ω ↦ Equiv.Perm.meshCount_reverse q ω)

theorem sameJointDist_complement : SameJointDist p q p.complement q.complement :=
  sameJointDist_of_equiv complementHostPerm
    (fun _ ω ↦ Equiv.Perm.meshCount_complement p ω)
    (fun _ ω ↦ Equiv.Perm.meshCount_complement q ω)

theorem sameJointDist_revComplement : SameJointDist p q p.revComplement q.revComplement :=
  sameJointDist_of_equiv revComplementHostPerm
    (fun _ ω ↦ Equiv.Perm.meshCount_revComplement p ω)
    (fun _ ω ↦ Equiv.Perm.meshCount_revComplement q ω)

theorem sameJointDist_inv : SameJointDist p q p.inv q.inv :=
  sameJointDist_of_equiv (fun n ↦ Equiv.inv (Equiv.Perm (Fin n)))
    (fun _ ω ↦ Equiv.Perm.meshCount_inv p ω) (fun _ ω ↦ Equiv.Perm.meshCount_inv q ω)

@[simp, grind =] theorem jointGenPoly_reverse (n : ℕ) :
    jointGenPoly p.reverse q.reverse n = jointGenPoly p q n :=
  (jointGenPoly_eq_of_sameJointDist (sameJointDist_reverse p q) n).symm

@[simp, grind =] theorem jointGenPoly_complement (n : ℕ) :
    jointGenPoly p.complement q.complement n = jointGenPoly p q n :=
  (jointGenPoly_eq_of_sameJointDist (sameJointDist_complement p q) n).symm

@[simp, grind =] theorem jointGenPoly_revComplement (n : ℕ) :
    jointGenPoly p.revComplement q.revComplement n = jointGenPoly p q n :=
  (jointGenPoly_eq_of_sameJointDist (sameJointDist_revComplement p q) n).symm

@[simp, grind =] theorem jointGenPoly_inv (n : ℕ) :
    jointGenPoly p.inv q.inv n = jointGenPoly p q n :=
  (jointGenPoly_eq_of_sameJointDist (sameJointDist_inv p q) n).symm

@[simp, grind =] theorem univarGenPoly_reverse (n : ℕ) :
    univarGenPoly p.reverse n = univarGenPoly p n :=
  (univarGenPoly_eq_of_isEquidistributed (sameJointDist_reverse p p).isEquidistributed_fst n).symm

@[simp, grind =] theorem univarGenPoly_complement (n : ℕ) :
    univarGenPoly p.complement n = univarGenPoly p n :=
  (univarGenPoly_eq_of_isEquidistributed
    (sameJointDist_complement p p).isEquidistributed_fst n).symm

@[simp, grind =] theorem univarGenPoly_revComplement (n : ℕ) :
    univarGenPoly p.revComplement n = univarGenPoly p n :=
  (univarGenPoly_eq_of_isEquidistributed
    (sameJointDist_revComplement p p).isEquidistributed_fst n).symm

@[simp, grind =] theorem univarGenPoly_inv (n : ℕ) : univarGenPoly p.inv n = univarGenPoly p n :=
  (univarGenPoly_eq_of_isEquidistributed (sameJointDist_inv p p).isEquidistributed_fst n).symm

theorem isJointEquidistributed_reverse : IsJointEquidistributed p p.reverse :=
  isJointEquidistributed_of_sameJointDist_swap
    (by simpa only [reverse_reverse] using sameJointDist_reverse p p.reverse)

theorem isJointEquidistributed_complement : IsJointEquidistributed p p.complement :=
  isJointEquidistributed_of_sameJointDist_swap
    (by simpa only [complement_complement] using sameJointDist_complement p p.complement)

theorem isJointEquidistributed_revComplement : IsJointEquidistributed p p.revComplement :=
  isJointEquidistributed_of_sameJointDist_swap
    (by simpa only [revComplement_revComplement] using
      sameJointDist_revComplement p p.revComplement)

theorem isJointEquidistributed_inv : IsJointEquidistributed p p.inv :=
  isJointEquidistributed_of_sameJointDist_swap
    (by simpa only [inv_inv] using sameJointDist_inv p p.inv)

theorem isEquidistributed_reverse : IsEquidistributed p p.reverse :=
  (isJointEquidistributed_reverse p).isEquidistributed

theorem isEquidistributed_complement : IsEquidistributed p p.complement :=
  (isJointEquidistributed_complement p).isEquidistributed

theorem isEquidistributed_revComplement : IsEquidistributed p p.revComplement :=
  (isJointEquidistributed_revComplement p).isEquidistributed

theorem isEquidistributed_inv : IsEquidistributed p p.inv :=
  (isJointEquidistributed_inv p).isEquidistributed

theorem isWilfEquivalent_reverse : IsWilfEquivalent p p.reverse :=
  (isEquidistributed_reverse p).isWilfEquivalent

theorem isWilfEquivalent_complement : IsWilfEquivalent p p.complement :=
  (isEquidistributed_complement p).isWilfEquivalent

theorem isWilfEquivalent_revComplement : IsWilfEquivalent p p.revComplement :=
  (isEquidistributed_revComplement p).isWilfEquivalent

theorem isWilfEquivalent_inv : IsWilfEquivalent p p.inv :=
  (isEquidistributed_inv p).isWilfEquivalent

@[simp, grind =] theorem isJointEquidistributed_reverse_iff :
    IsJointEquidistributed p.reverse q.reverse ↔ IsJointEquidistributed p q :=
  (sameJointDist_reverse p q).isJointEquidistributed_iff.symm

@[simp, grind =] theorem isJointEquidistributed_complement_iff :
    IsJointEquidistributed p.complement q.complement ↔ IsJointEquidistributed p q :=
  (sameJointDist_complement p q).isJointEquidistributed_iff.symm

@[simp, grind =] theorem isJointEquidistributed_revComplement_iff :
    IsJointEquidistributed p.revComplement q.revComplement ↔ IsJointEquidistributed p q :=
  (sameJointDist_revComplement p q).isJointEquidistributed_iff.symm

@[simp, grind =] theorem isJointEquidistributed_inv_iff :
    IsJointEquidistributed p.inv q.inv ↔ IsJointEquidistributed p q :=
  (sameJointDist_inv p q).isJointEquidistributed_iff.symm

end DihedralDistributions

theorem isJointEquidistributed_complement_of_shaded_eq {p : MeshPattern}
    (hR : p.complement.shaded = p.shaded) :
    IsJointEquidistributed p ⟨p.pattern.complement, p.shaded⟩ := by
  rw [← hR]; exact isJointEquidistributed_complement p

theorem isJointEquidistributed_reverse_of_shaded_eq {p : MeshPattern}
    (hR : p.reverse.shaded = p.shaded) :
    IsJointEquidistributed p ⟨p.pattern.reverse, p.shaded⟩ := by
  rw [← hR]; exact isJointEquidistributed_reverse p

theorem isJointEquidistributed_revComplement_of_shaded_eq {p : MeshPattern}
    (hR : p.revComplement.shaded = p.shaded) :
    IsJointEquidistributed p ⟨p.pattern.revComplement, p.shaded⟩ := by
  rw [← hR]; exact isJointEquidistributed_revComplement p

theorem isJointEquidistributed_of_complement_shaded (τ : PatternPerm)
    (R : Finset (Fin (τ.size + 1) × Fin (τ.size + 1)))
    (hR : R.map (complementBoxEquiv τ.size).toEmbedding = R) :
    IsJointEquidistributed ⟨τ, R⟩ ⟨τ.complement, R⟩ :=
  isJointEquidistributed_complement_of_shaded_eq (p := ⟨τ, R⟩) hR

theorem isJointEquidistributed_of_reverse_shaded (τ : PatternPerm)
    (R : Finset (Fin (τ.size + 1) × Fin (τ.size + 1)))
    (hR : R.map (reverseBoxEquiv τ.size).toEmbedding = R) :
    IsJointEquidistributed ⟨τ, R⟩ ⟨τ.reverse, R⟩ :=
  isJointEquidistributed_reverse_of_shaded_eq (p := ⟨τ, R⟩) hR

theorem isJointEquidistributed_of_revComplement_shaded (τ : PatternPerm)
    (R : Finset (Fin (τ.size + 1) × Fin (τ.size + 1)))
    (hR : R.map (revComplementBoxEquiv τ.size).toEmbedding = R) :
    IsJointEquidistributed ⟨τ, R⟩ ⟨τ.revComplement, R⟩ :=
  isJointEquidistributed_revComplement_of_shaded_eq (p := ⟨τ, R⟩)
    ((shaded_revComplement ⟨τ, R⟩).trans hR)

theorem isJointEquidistributed_perm123_perm321_of_complement_shaded
    (R : Finset (Fin 4 × Fin 4)) (hR : R.map (complementBoxEquiv 3).toEmbedding = R) :
    IsJointEquidistributed ⟨PatternPerm.perm123, R⟩ ⟨PatternPerm.perm321, R⟩ :=
  isJointEquidistributed_of_complement_shaded PatternPerm.perm123 R hR

theorem isJointEquidistributed_perm123_perm321_of_reverse_shaded
    (R : Finset (Fin 4 × Fin 4)) (hR : R.map (reverseBoxEquiv 3).toEmbedding = R) :
    IsJointEquidistributed ⟨PatternPerm.perm123, R⟩ ⟨PatternPerm.perm321, R⟩ :=
  isJointEquidistributed_of_reverse_shaded PatternPerm.perm123 R hR

theorem isJointEquidistributed_inv_of_isSymmetricShading {p : MeshPattern}
    (hp : p.IsSymmetricShading) : IsJointEquidistributed p ⟨p.pattern.inv, p.shaded⟩ := by
  rw [← (isSymmetricShading_iff_shaded_inv p).mp hp]; exact isJointEquidistributed_inv p

/-- Symmetric `(123, R)` mesh pattern with lower-left corner shading `{0, 1, 2}² ∪ {(3, 3)}`. -/
@[expose] def boxedLowerLeftCorner123 : MeshPattern := ofBoxes PatternPerm.perm123
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 3)] (by decide)

/-- Symmetric `(321, R)` mesh pattern with lower-left corner shading `{0, 1, 2}² ∪ {(3, 3)}`. -/
@[expose] def boxedLowerLeftCorner321 : MeshPattern := ofBoxes PatternPerm.perm321
  [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 3)] (by decide)

/-- Symmetric `(123, R)` mesh pattern with upper-right corner shading `{(0, 0)} ∪ {1, 2, 3}²`. -/
@[expose] def boxedUpperRightCorner123 : MeshPattern := ofBoxes PatternPerm.perm123
  [(0, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)] (by decide)

/-- Symmetric `(321, R)` mesh pattern with upper-right corner shading `{(0, 0)} ∪ {1, 2, 3}²`. -/
@[expose] def boxedUpperRightCorner321 : MeshPattern := ofBoxes PatternPerm.perm321
  [(0, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)] (by decide)

theorem boxedLowerLeftCorner123_def : boxedLowerLeftCorner123 = ofBoxes PatternPerm.perm123
    [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 3)]
    (by decide) := rfl

theorem boxedLowerLeftCorner321_def : boxedLowerLeftCorner321 = ofBoxes PatternPerm.perm321
    [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2), (3, 3)]
    (by decide) := rfl

theorem boxedUpperRightCorner123_def : boxedUpperRightCorner123 = ofBoxes PatternPerm.perm123
    [(0, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]
    (by decide) := rfl

theorem boxedUpperRightCorner321_def : boxedUpperRightCorner321 = ofBoxes PatternPerm.perm321
    [(0, 0), (1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3)]
    (by decide) := rfl

@[simp, grind =] theorem pattern_boxedLowerLeftCorner123 :
    boxedLowerLeftCorner123.pattern = PatternPerm.perm123 := rfl

@[simp, grind =] theorem pattern_boxedLowerLeftCorner321 :
    boxedLowerLeftCorner321.pattern = PatternPerm.perm321 := rfl

@[simp, grind =] theorem pattern_boxedUpperRightCorner123 :
    boxedUpperRightCorner123.pattern = PatternPerm.perm123 := rfl

@[simp, grind =] theorem pattern_boxedUpperRightCorner321 :
    boxedUpperRightCorner321.pattern = PatternPerm.perm321 := rfl

theorem isSymmetricShading_boxedCorner :
    boxedLowerLeftCorner123.IsSymmetricShading ∧ boxedLowerLeftCorner321.IsSymmetricShading ∧
      boxedUpperRightCorner123.IsSymmetricShading ∧
      boxedUpperRightCorner321.IsSymmetricShading := by decide

@[simp, grind =] theorem revComplement_boxedLowerLeftCorner123 :
    boxedLowerLeftCorner123.revComplement = boxedUpperRightCorner123 :=
  eq_of_pattern_eq PatternPerm.revComplement_perm123 (by decide)

@[simp, grind =] theorem revComplement_boxedLowerLeftCorner321 :
    boxedLowerLeftCorner321.revComplement = boxedUpperRightCorner321 :=
  eq_of_pattern_eq PatternPerm.revComplement_perm321 (by decide)

theorem sameJointDist_boxedLowerLeftCorner_boxedUpperRightCorner :
    SameJointDist boxedLowerLeftCorner123 boxedLowerLeftCorner321
      boxedUpperRightCorner123 boxedUpperRightCorner321 :=
  revComplement_boxedLowerLeftCorner123 ▸ revComplement_boxedLowerLeftCorner321 ▸
    sameJointDist_revComplement boxedLowerLeftCorner123 boxedLowerLeftCorner321

/-- Conjecture (Lv and Zhang, 2026): both boxed-corner symmetric `(123, 321)` mesh pattern pairs
`(boxedLowerLeftCorner123, boxedLowerLeftCorner321)` and
`(boxedUpperRightCorner123, boxedUpperRightCorner321)` are jointly equidistributed across all
symmetric groups `S_n`. -/
def BoxedCornerJointConjecture : Prop :=
  IsJointEquidistributed boxedLowerLeftCorner123 boxedLowerLeftCorner321 ∧
    IsJointEquidistributed boxedUpperRightCorner123 boxedUpperRightCorner321

theorem boxedCornerJointConjecture_def : BoxedCornerJointConjecture =
    (IsJointEquidistributed boxedLowerLeftCorner123 boxedLowerLeftCorner321 ∧
      IsJointEquidistributed boxedUpperRightCorner123 boxedUpperRightCorner321) := by rfl

theorem boxedCornerJointConjecture_iff : BoxedCornerJointConjecture ↔
    IsJointEquidistributed boxedLowerLeftCorner123 boxedLowerLeftCorner321 ∧
      IsJointEquidistributed boxedUpperRightCorner123 boxedUpperRightCorner321 := Iff.rfl

theorem boxedCornerJointConjecture_iff_lowerLeft :
    BoxedCornerJointConjecture ↔
      IsJointEquidistributed boxedLowerLeftCorner123 boxedLowerLeftCorner321 :=
  and_iff_left_of_imp
    sameJointDist_boxedLowerLeftCorner_boxedUpperRightCorner.isJointEquidistributed_iff.mp

theorem BoxedCornerJointConjecture.isWilfEquivalent (h : BoxedCornerJointConjecture) :
    IsWilfEquivalent boxedLowerLeftCorner123 boxedLowerLeftCorner321 ∧
      IsWilfEquivalent boxedUpperRightCorner123 boxedUpperRightCorner321 :=
  ⟨h.1.isWilfEquivalent, h.2.isWilfEquivalent⟩

private lemma jointMeshCount_eq_zero_of_lt_left {n k ℓ : ℕ} {p q : MeshPattern}
    (h : ∀ ω : Equiv.Perm (Fin n), ω.meshCount p < k) : jointMeshCount n p q k ℓ = 0 := by
  rw [jointMeshCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun ω _ hω ↦ (ne_of_lt (h ω)) hω.1

private lemma jointMeshCount_comm_of_fin {n : ℕ} {p q : MeshPattern}
    (hp : p.pattern.size = 3) (hq : q.pattern.size = 3)
    (hfin : ∀ k ℓ : Fin (n.choose 3 + 1),
      jointMeshCount n p q k.val ℓ.val = jointMeshCount n p q ℓ.val k.val) (k ℓ : ℕ) :
    jointMeshCount n p q k ℓ = jointMeshCount n p q ℓ k := by
  have hz : ∀ {a b}, ¬ a < n.choose 3 + 1 →
      jointMeshCount n p q a b = 0 ∧ jointMeshCount n p q b a = 0 := fun ha ↦
    ⟨jointMeshCount_eq_zero_of_lt_left fun ω ↦
       lt_of_le_of_lt (hp ▸ ω.meshCount_le_choose p) (not_lt.mp ha),
     (jointMeshCount_swap n p q _ _).trans <| jointMeshCount_eq_zero_of_lt_left fun ω ↦
       lt_of_le_of_lt (hq ▸ ω.meshCount_le_choose q) (not_lt.mp ha)⟩
  by_cases hk : k < n.choose 3 + 1
  · by_cases hℓ : ℓ < n.choose 3 + 1
    · exact hfin ⟨k, hk⟩ ⟨ℓ, hℓ⟩
    · rw [(hz hℓ).2, (hz hℓ).1]
  · rw [(hz hk).1, (hz hk).2]

/-- Unconditional verification of `BoxedCornerJointConjecture` on `S_n` for all `n ≤ 4`. -/
theorem jointMeshCount_boxedCorner_le_four {n : ℕ} (hn : n ≤ 4) (k ℓ : ℕ) :
    jointMeshCount n boxedLowerLeftCorner123 boxedLowerLeftCorner321 k ℓ =
      jointMeshCount n boxedLowerLeftCorner123 boxedLowerLeftCorner321 ℓ k ∧
    jointMeshCount n boxedUpperRightCorner123 boxedUpperRightCorner321 k ℓ =
      jointMeshCount n boxedUpperRightCorner123 boxedUpperRightCorner321 ℓ k := by
  have hfin : ∀ a b : Fin (n.choose 3 + 1),
      jointMeshCount n boxedLowerLeftCorner123 boxedLowerLeftCorner321 a.val b.val =
        jointMeshCount n boxedLowerLeftCorner123 boxedLowerLeftCorner321 b.val a.val := by
    obtain rfl | rfl | rfl | rfl | rfl : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    all_goals decide
  have hLL := jointMeshCount_comm_of_fin rfl rfl hfin k ℓ
  have hsd :=
    (sameJointDist_def _ _ _ _).mp sameJointDist_boxedLowerLeftCorner_boxedUpperRightCorner
  exact ⟨hLL, by rw [← hsd n k ℓ, ← hsd n ℓ k, hLL]⟩

theorem example123Mesh_dihedral_transforms :
    example123Mesh.reverse =
      ofBoxes PatternPerm.perm321 [(0, 1), (1, 1), (2, 2), (3, 0)] (by decide) ∧
    example123Mesh.complement =
      ofBoxes PatternPerm.perm321 [(0, 3), (1, 1), (2, 2), (3, 2)] (by decide) ∧
    example123Mesh.revComplement =
      ofBoxes PatternPerm.perm123 [(0, 2), (1, 2), (2, 1), (3, 3)] (by decide) ∧
    example123Mesh.inv =
      ofBoxes PatternPerm.perm123 [(0, 0), (1, 2), (1, 3), (2, 1)] (by decide) ∧
    example123Mesh.inv ≠ example123Mesh :=
  ⟨by decide, by decide, eq_of_pattern_eq PatternPerm.revComplement_perm123 (by decide),
   by decide, by decide⟩

theorem isJointEquidistributed_example123Mesh_inv :
    IsJointEquidistributed example123Mesh example123Mesh.inv :=
  isJointEquidistributed_inv example123Mesh

end Combinatorics.MeshPattern
