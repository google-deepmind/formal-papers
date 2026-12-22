module

public import PaperLib.Combinatorics.Digraph.PathJoin

/-!
# Graded Join Product on Augmented GLMY Regular Path Spaces

This module develops the graded join multiplication on augmented GLMY regular path spaces over
disjoint vertex sets $X$ and $Y$, together with its graded Leibniz boundary law and standard
bilinear pairing identities under standard Lean axioms:

1. **Regular path embeddings and bilinear join**: `PathHomology.regInl`, `PathHomology.regInr`,
   and `PathHomology.regJoin`, together with disjointness and injectivity of embedded and
   concatenated regular paths.
2. **Graded augmented join multiplication and Leibniz boundary law**: `PathHomology.joinPath`
   across all integer degrees $i, j \in \mathbb{Z}$, degree-shift compatibility with `augCast`,
   and the graded Leibniz identity `PathHomology.augBoundary_joinPath`:
   $\partial_{i+j+1}(u \ast v) = (\partial_i u) \ast v + (-1)^{i+1}\, u \ast (\partial_j v)$.
3. **Standard pairing compatibility and bidegree orthogonality**: multiplicativity
   `PathHomology.augStdPairing_joinPath_eq` and distinct-bidegree orthogonality
   `PathHomology.augStdPairing_joinPath_of_ne` under `augStdPairing`.

## Literature references

- A. Grigor'yan, Y. Muranov, S.-T. Yau, *Homologies of digraphs and Künneth formulas*, Comm. Anal.
  Geom. 25 (2017), 969–1018.
- A. Grigor'yan, Y. Lin, Y. Muranov, S.-T. Yau, *Path complexes and their homologies*, J. Math.
  Sci. 248 (2020), no. 5, 564–599.

## Main declarations

- `PathHomology.regInl`, `PathHomology.regInr`, `PathHomology.regJoin`
- `PathHomology.joinPath`, `PathHomology.augBoundary_joinPath`
- `PathHomology.augStdPairing_joinPath_eq`, `PathHomology.augStdPairing_joinPath_of_ne`

## References

* Alexander Grigor'yan, Yong Lin, Shing-Tung Yau, *Torsion of digraphs and path complexes*,
  arXiv:2012.07302 (2020) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace PathHomology

section JoinEmbeddingsAndDisjointness
variable {X : Type u} {Y : Type v}

private noncomputable def toAug (R : Type*) [CommRing R] (V : Type*) (p : ℕ) :
    RegularPathSpace R V p ≃ₗ[R] AugmentedRegularSpace R V (p : ℤ) :=
  LinearEquiv.refl R _

private theorem reg_lin_eq {R : Type*} [CommRing R] {V M : Type*} [AddCommMonoid M] [Module R M]
    {p : ℕ} (f g : RegularPathSpace R V p →ₗ[R] M)
    (h : ∀ x, f (regBasisElem R x) = g (regBasisElem R x)) (u : RegularPathSpace R V p) :
    f u = g u :=
  LinearMap.congr_fun
    (Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by simpa [regBasisElem_def] using h x)) u

/-- Embed regular `p`-chains on `X` into `X ⊕ Y` via `RegularPath.inl`. -/
noncomputable def regInl (R : Type*) [CommRing R] {X : Type u} {Y : Type v} (p : ℕ) :
    RegularPathSpace R X p →ₗ[R] RegularPathSpace R (X ⊕ Y) p :=
  Finsupp.lmapDomain R R RegularPath.inl

theorem regInl_def (R : Type*) [CommRing R] {X : Type u} {Y : Type v} (p : ℕ) :
    regInl (X := X) (Y := Y) R p = Finsupp.lmapDomain R R RegularPath.inl := by rfl

@[simp] theorem regInl_regBasisElem (R : Type*) [CommRing R] {p : ℕ} (x : RegularPath X p) :
    regInl (Y := Y) R p (regBasisElem R x) = regBasisElem R (x.inl (Y := Y)) := by
  rw [regInl_def, regBasisElem_def, regBasisElem_def]
  exact Finsupp.mapDomain_single

@[simp] theorem regInl_apply_inl (R : Type*) [CommRing R] {p : ℕ} (u : RegularPathSpace R X p)
    (x : RegularPath X p) : regInl (Y := Y) R p u x.inl = u x :=
  Finsupp.mapDomain_apply' Set.univ u (by simp) RegularPath.inl_injective.injOn (Set.mem_univ x)

/-- Embed regular `q`-chains on `Y` into `X ⊕ Y` via `RegularPath.inr`. -/
noncomputable def regInr (R : Type*) [CommRing R] {X : Type u} {Y : Type v} (q : ℕ) :
    RegularPathSpace R Y q →ₗ[R] RegularPathSpace R (X ⊕ Y) q :=
  Finsupp.lmapDomain R R RegularPath.inr

theorem regInr_def (R : Type*) [CommRing R] (X : Type u) {Y : Type v} (q : ℕ) :
    regInr (X := X) (Y := Y) R q = Finsupp.lmapDomain R R RegularPath.inr := by rfl

@[simp] theorem regInr_regBasisElem (R : Type*) [CommRing R] {q : ℕ} (y : RegularPath Y q) :
    regInr (X := X) R q (regBasisElem R y) = regBasisElem R (y.inr (X := X)) := by
  rw [regInr_def R X q, regBasisElem_def, regBasisElem_def]
  exact Finsupp.mapDomain_single

@[simp] theorem regInr_apply_inr (R : Type*) [CommRing R] {q : ℕ} (v : RegularPathSpace R Y q)
    (y : RegularPath Y q) : regInr (X := X) R q v y.inr = v y :=
  Finsupp.mapDomain_apply' Set.univ v (by simp) RegularPath.inr_injective.injOn (Set.mem_univ y)

/-- Bilinear join product on regular path spaces:
$e_x \otimes e_y \mapsto e_{x \cdot y}$. -/
noncomputable def regJoin (R : Type*) [CommRing R] {X : Type u} {Y : Type v} (p q : ℕ) :
    RegularPathSpace R X p →ₗ[R] RegularPathSpace R Y q →ₗ[R]
      RegularPathSpace R (X ⊕ Y) (p + q + 1) :=
  Finsupp.linearCombination R fun x : RegularPath X p ↦
    Finsupp.linearCombination R fun y : RegularPath Y q ↦
      regBasisElem R (x.join y)

theorem regJoin_def (R : Type*) [CommRing R] {X : Type u} {Y : Type v} (p q : ℕ) :
    regJoin (X := X) (Y := Y) R p q =
      Finsupp.linearCombination R fun x : RegularPath X p ↦
        Finsupp.linearCombination R fun y : RegularPath Y q ↦
          regBasisElem R (x.join y) := by rfl

@[simp] theorem regJoin_regBasisElem (R : Type*) [CommRing R] {p q : ℕ}
    (x : RegularPath X p) (y : RegularPath Y q) :
    regJoin R p q (regBasisElem R x) (regBasisElem R y) = regBasisElem R (x.join y) := by
  rw [regJoin_def, regBasisElem_def, regBasisElem_def, Finsupp.linearCombination_single,
    one_smul, Finsupp.linearCombination_single, one_smul]

@[simp] theorem regJoin_apply_join (R : Type*) [CommRing R] {p q : ℕ}
    (u : RegularPathSpace R X p) (v : RegularPathSpace R Y q)
    (x : RegularPath X p) (y : RegularPath Y q) :
    regJoin R p q u v (x.join y) = u x * v y := by
  classical
  induction u using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply, add_apply]; rw [ha, hb]; ring
  | single x' c =>
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add, add_apply]; rw [ha, hb]; ring
    | single y' d =>
      have hx : Finsupp.single x' c = c • regBasisElem R x' := by simp [regBasisElem_def]
      have hy : Finsupp.single y' d = d • regBasisElem R y' := by simp [regBasisElem_def]
      rw [hx, hy]
      simp only [map_smul, LinearMap.smul_apply, regJoin_regBasisElem, smul_apply,
        smul_eq_mul]
      by_cases hxy : x' = x ∧ y' = y
      · rcases hxy with ⟨rfl, rfl⟩; simp; ring
      · have hne : x'.join y' ≠ x.join y := fun he ↦ by
          have :=
            RegularPath.join_injective (p := p) (q := q) (a₁ := (x', y')) (a₂ := (x, y)) he
          exact hxy ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
        rw [regBasisElem_of_ne hne, mul_zero, mul_zero]
        rcases not_and_or.mp hxy with h | h <;>
          simp [regBasisElem_of_ne h, mul_zero, zero_mul]

private theorem regularPath_inl_ne_inr {r : ℕ} (x : RegularPath X r) (y : RegularPath Y r) :
    x.inl ≠ y.inr := fun h ↦ by
  have h0 := congrArg (fun γ : RegularPath (X ⊕ Y) r ↦ γ.val 0) h
  simp only [RegularPath.inl_coe, ElementaryPath.inl_apply, RegularPath.inr_coe,
    ElementaryPath.inr_apply] at h0
  exact Sum.inl_ne_inr h0

private theorem regularPath_inl_ne_join_cast {r p q : ℕ} (hpq : p + q + 1 = r)
    (x : RegularPath X r) (x' : RegularPath X p) (y' : RegularPath Y q)
    (hreg : ElementaryPath.IsRegular ((x'.join y').val ∘ Fin.cast (by rw [hpq]))) :
    x.inl ≠ ⟨(x'.join y').val ∘ Fin.cast (by rw [hpq]), hreg⟩ := fun h ↦ by
  have hlast := congrArg (fun γ : RegularPath (X ⊕ Y) r ↦ γ.val (Fin.last r)) h
  rw [RegularPath.inl_coe, ElementaryPath.inl_apply] at hlast
  have hi : (⟨r, by omega⟩ : Fin (p + q + 1 + 1)) = ⟨p + 1 + (Fin.last q).val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  change Sum.inl (x.val (Fin.last r)) = (x'.join y').val ⟨r, by omega⟩ at hlast
  rw [hi, RegularPath.join_coe, ElementaryPath.join_inr_part] at hlast
  exact Sum.inl_ne_inr hlast

private theorem regularPath_inr_ne_join_cast {r p q : ℕ} (hpq : p + q + 1 = r)
    (y : RegularPath Y r) (x' : RegularPath X p) (y' : RegularPath Y q)
    (hreg : ElementaryPath.IsRegular ((x'.join y').val ∘ Fin.cast (by rw [hpq]))) :
    y.inr ≠ ⟨(x'.join y').val ∘ Fin.cast (by rw [hpq]), hreg⟩ := fun h ↦ by
  have h0 := congrArg (fun γ : RegularPath (X ⊕ Y) r ↦ γ.val 0) h
  rw [RegularPath.inr_coe, ElementaryPath.inr_apply] at h0
  have hi : (⟨0, by omega⟩ : Fin (p + q + 1 + 1)) = ⟨(0 : Fin (p + 1)).val, by omega⟩ := rfl
  change Sum.inr (y.val 0) = (x'.join y').val ⟨0, by omega⟩ at h0
  rw [hi, RegularPath.join_coe, ElementaryPath.join_inl_part] at h0
  exact Sum.inr_ne_inl h0

private theorem regularPath_join_cast_inj {r p₁ q₁ p₂ q₂ : ℕ}
    {h₁ : p₁ + q₁ + 1 = r} {h₂ : p₂ + q₂ + 1 = r}
    {x₁ : RegularPath X p₁} {y₁ : RegularPath Y q₁}
    {x₂ : RegularPath X p₂} {y₂ : RegularPath Y q₂}
    {hr₁ : ElementaryPath.IsRegular ((x₁.join y₁).val ∘ Fin.cast (by rw [h₁]))}
    {hr₂ : ElementaryPath.IsRegular ((x₂.join y₂).val ∘ Fin.cast (by rw [h₂]))}
    (heq : (⟨(x₁.join y₁).val ∘ Fin.cast (by rw [h₁]), hr₁⟩ : RegularPath (X ⊕ Y) r) =
      ⟨(x₂.join y₂).val ∘ Fin.cast (by rw [h₂]), hr₂⟩) :
    p₁ = p₂ ∧ q₁ = q₂ := by
  rcases lt_trichotomy p₁ p₂ with hlt | rfl | hgt
  · exfalso
    have hk := congrArg (fun γ : RegularPath (X ⊕ Y) r ↦ γ.val ⟨p₁ + 1, by omega⟩) heq
    change (x₁.join y₁).val ⟨p₁ + 1 + (0 : Fin (q₁ + 1)).val, by omega⟩ =
      (x₂.join y₂).val ⟨(⟨p₁ + 1, by omega⟩ : Fin (p₂ + 1)).val, by omega⟩ at hk
    rw [RegularPath.join_coe, RegularPath.join_coe, ElementaryPath.join_inr_part,
      ElementaryPath.join_inl_part] at hk
    exact Sum.inr_ne_inl hk
  · exact ⟨rfl, by omega⟩
  · exfalso
    have hk := congrArg (fun γ : RegularPath (X ⊕ Y) r ↦ γ.val ⟨p₂ + 1, by omega⟩) heq
    change (x₁.join y₁).val ⟨(⟨p₂ + 1, by omega⟩ : Fin (p₁ + 1)).val, by omega⟩ =
      (x₂.join y₂).val ⟨p₂ + 1 + (0 : Fin (q₂ + 1)).val, by omega⟩ at hk
    rw [RegularPath.join_coe, RegularPath.join_coe, ElementaryPath.join_inl_part,
      ElementaryPath.join_inr_part] at hk
    exact Sum.inl_ne_inr hk

private theorem regularPath_join_cast_eq_iff {r p q : ℕ} {h : p + q + 1 = r}
    {x₁ x₂ : RegularPath X p} {y₁ y₂ : RegularPath Y q}
    {hr₁ : ElementaryPath.IsRegular ((x₁.join y₁).val ∘ Fin.cast (by rw [h]))}
    {hr₂ : ElementaryPath.IsRegular ((x₂.join y₂).val ∘ Fin.cast (by rw [h]))} :
    (⟨(x₁.join y₁).val ∘ Fin.cast (by rw [h]), hr₁⟩ : RegularPath (X ⊕ Y) r) =
      ⟨(x₂.join y₂).val ∘ Fin.cast (by rw [h]), hr₂⟩ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun heq ↦ ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hxy : x₁.join y₁ = x₂.join y₂ := RegularPath.ext fun k ↦
    congrArg (fun γ : RegularPath (X ⊕ Y) r ↦ γ.val ⟨k.val, by omega⟩) heq
  have hp := RegularPath.join_injective (p := p) (q := q) (a₁ := (x₁, y₁)) (a₂ := (x₂, y₂)) hxy
  exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩

end JoinEmbeddingsAndDisjointness

section AugmentedJoinProduct
variable {X : Type u} {Y : Type v}

/-- Bilinear augmented join multiplication
`joinPath R i j : AugmentedRegularSpace R X i →ₗ[R] AugmentedRegularSpace R Y j →ₗ[R]
AugmentedRegularSpace R (X ⊕ Y) (i + j + 1)`. -/
noncomputable def joinPath (R : Type*) [CommRing R] {X : Type u} {Y : Type v} (i j : ℤ) :
    AugmentedRegularSpace R X i →ₗ[R] AugmentedRegularSpace R Y j →ₗ[R]
      AugmentedRegularSpace R (X ⊕ Y) (i + j + 1) :=
  match i, j with
  | Int.negSucc 0, Int.negSucc 0 =>
    LinearMap.mk₂ R
      (fun u v ↦ (u (augEmpty X) * v (augEmpty Y)) • augEmptyElem R (X ⊕ Y))
      (fun _ _ _ ↦ by simp only [add_apply, add_mul, add_smul])
      (fun _ _ _ ↦ by simp only [smul_apply, smul_eq_mul, mul_assoc, mul_smul])
      (fun _ _ _ ↦ by simp only [add_apply, mul_add, add_smul])
      (fun _ _ _ ↦ by simp only [smul_apply, smul_eq_mul, mul_left_comm, mul_smul])
  | Int.ofNat p, Int.negSucc 0 =>
    LinearMap.mk₂ R
      (fun u v ↦ v (augEmpty Y) •
        augCast R (X ⊕ Y) (by simp [Int.ofNat_eq_natCast] :
          Int.ofNat p = Int.ofNat p + Int.negSucc 0 + 1)
          (toAug R (X ⊕ Y) p (regInl R p ((toAug R X p).symm u))))
      (fun _ _ _ ↦ by simp only [map_add, smul_add])
      (fun c _ _ ↦ by simp only [map_smul, smul_comm c])
      (fun _ _ _ ↦ by simp only [add_apply, add_smul])
      (fun _ _ _ ↦ by simp only [smul_apply, smul_eq_mul, mul_smul])
  | Int.negSucc 0, Int.ofNat q =>
    LinearMap.mk₂ R
      (fun u v ↦ u (augEmpty X) •
        augCast R (X ⊕ Y) (by simp [Int.ofNat_eq_natCast] :
          Int.ofNat q = Int.negSucc 0 + Int.ofNat q + 1)
          (toAug R (X ⊕ Y) q (regInr R q ((toAug R Y q).symm v))))
      (fun _ _ _ ↦ by simp only [add_apply, add_smul])
      (fun _ _ _ ↦ by simp only [smul_apply, smul_eq_mul, mul_smul])
      (fun _ _ _ ↦ by simp only [map_add, smul_add])
      (fun c _ _ ↦ by simp only [map_smul, smul_comm c])
  | Int.ofNat p, Int.ofNat q => regJoin R p q
  | _, _ => 0

@[simp] theorem joinPath_negOne_negOne (R : Type*) [CommRing R]
    (u : AugmentedRegularSpace R X (-1)) (v : AugmentedRegularSpace R Y (-1)) :
    joinPath R (-1) (-1) u v = (u (augEmpty X) * v (augEmpty Y)) • augEmptyElem R (X ⊕ Y) := by
  rfl

@[simp] theorem joinPath_ofNat_negOne (R : Type*) [CommRing R] (p : ℕ)
    (u : RegularPathSpace R X p) (v : AugmentedRegularSpace R Y (-1)) :
    joinPath R (p : ℤ) (-1) u v =
      v (augEmpty Y) • augCast R (X ⊕ Y) (by omega : (p : ℤ) = (p : ℤ) + (-1) + 1)
        (regInl R p u) := by
  rfl

@[simp] theorem joinPath_negOne_ofNat (R : Type*) [CommRing R] (q : ℕ)
    (u : AugmentedRegularSpace R X (-1)) (v : RegularPathSpace R Y q) :
    joinPath R (-1) (q : ℤ) u v =
      u (augEmpty X) • augCast R (X ⊕ Y) (by omega : (q : ℤ) = (-1) + (q : ℤ) + 1)
        (regInr R q v) := by
  rfl

@[simp] theorem joinPath_ofNat_ofNat (R : Type*) [CommRing R] (p q : ℕ)
    (u : RegularPathSpace R X p) (v : RegularPathSpace R Y q) :
    joinPath R (p : ℤ) (q : ℤ) u v = regJoin R p q u v := by
  rfl

@[simp] theorem joinPath_lt_negOne_left (R : Type*) [CommRing R] {i j : ℤ} (hi : i < -1)
    (u : AugmentedRegularSpace R X i) (v : AugmentedRegularSpace R Y j) :
    joinPath R i j u v = 0 := by
  have : IsEmpty (AugPath X i) := isEmpty_augPath_of_lt_negOne hi
  have hu : u = 0 := Finsupp.ext fun x ↦ isEmptyElim x
  rw [hu, map_zero, LinearMap.zero_apply]

@[simp] theorem joinPath_lt_negOne_right (R : Type*) [CommRing R] {i j : ℤ} (hj : j < -1)
    (u : AugmentedRegularSpace R X i) (v : AugmentedRegularSpace R Y j) :
    joinPath R i j u v = 0 := by
  have : IsEmpty (AugPath Y j) := isEmpty_augPath_of_lt_negOne hj
  have hv : v = 0 := Finsupp.ext fun y ↦ isEmptyElim y
  rw [hv, map_zero]

@[simp] theorem augBasisElem_negOne (R : Type*) [Semiring R] (x : AugPath X (-1)) :
    augBasisElem R x = augEmptyElem R X := by
  rw [eq_augEmpty x, augEmptyElem_def]

theorem joinPath_augBasisElem_negOne_negOne (R : Type*) [CommRing R]
    (x : AugPath X (-1)) (y : AugPath Y (-1)) :
    joinPath R (-1) (-1) (augBasisElem R x) (augBasisElem R y) = augEmptyElem R (X ⊕ Y) := by
  rw [augBasisElem_negOne, augBasisElem_negOne, joinPath_negOne_negOne]
  simp only [augEmptyElem_apply, mul_one, one_smul]

theorem joinPath_augBasisElem_ofNat_negOne (R : Type*) [CommRing R] {p : ℕ}
    (x : RegularPath X p) (y : AugPath Y (-1)) :
    joinPath R (p : ℤ) (-1) (augBasisElem R (i := (p : ℤ)) x) (augBasisElem R y) =
      augCast R (X ⊕ Y) (by omega : (p : ℤ) = (p : ℤ) + (-1) + 1)
        (regBasisElem R (x.inl (Y := Y))) := by
  rw [augBasisElem_ofNat, augBasisElem_negOne, joinPath_ofNat_negOne]
  simp

theorem joinPath_augBasisElem_negOne_ofNat (R : Type*) [CommRing R] {q : ℕ}
    (x : AugPath X (-1)) (y : RegularPath Y q) :
    joinPath R (-1) (q : ℤ) (augBasisElem R x) (augBasisElem R (i := (q : ℤ)) y) =
      augCast R (X ⊕ Y) (by omega : (q : ℤ) = (-1) + (q : ℤ) + 1)
        (regBasisElem R (y.inr (X := X))) := by
  rw [augBasisElem_negOne, augBasisElem_ofNat, joinPath_negOne_ofNat]
  simp

theorem joinPath_augBasisElem_ofNat_ofNat (R : Type*) [CommRing R] {p q : ℕ}
    (x : RegularPath X p) (y : RegularPath Y q) :
    joinPath R (p : ℤ) (q : ℤ) (augBasisElem R (i := (p : ℤ)) x)
        (augBasisElem R (i := (q : ℤ)) y) = regBasisElem R (x.join y) := by
  rw [augBasisElem_ofNat, augBasisElem_ofNat, joinPath_ofNat_ofNat, regJoin_regBasisElem]

theorem augBoundary_augCast (R : Type*) [CommRing R] {V : Type*} {i j : ℤ} (h : i = j)
    (v : AugmentedRegularSpace R V i) :
    augBoundary R V j (augCast R V h v) =
      augCast R V (congrArg (· - 1) h) (augBoundary R V i v) := by
  subst h; rfl

private theorem joinPath_augCast_left (R : Type*) [CommRing R] {i₁ i₂ j : ℤ} (h : i₁ = i₂)
    (u : AugmentedRegularSpace R X i₁) (v : AugmentedRegularSpace R Y j) :
    joinPath R i₂ j (augCast R X h u) v =
      augCast R (X ⊕ Y) (by rw [h]) (joinPath R i₁ j u v) := by
  subst h; rfl

private theorem joinPath_augCast_right (R : Type*) [CommRing R] {i j₁ j₂ : ℤ} (h : j₁ = j₂)
    (u : AugmentedRegularSpace R X i) (v : AugmentedRegularSpace R Y j₁) :
    joinPath R i j₂ u (augCast R Y h v) =
      augCast R (X ⊕ Y) (by rw [h]) (joinPath R i j₁ u v) := by
  subst h; rfl

private theorem augCast_units_smul (R : Type*) [CommRing R] {V : Type*} {i j : ℤ} (h : i = j)
    (u : ℤˣ) (v : AugmentedRegularSpace R V i) :
    u • augCast R V h v = augCast R V h (u • v) := by
  subst h; rfl

private theorem augBoundary_negOne_eq (R : Type*) [CommRing R] {V : Type*}
    (v : AugmentedRegularSpace R V (-1)) : augBoundary R V (-1) v = 0 := rfl

private theorem joinPath_toAug_negOne (R : Type*) [CommRing R] (p : ℕ)
    (u : RegularPathSpace R X p) (v : AugmentedRegularSpace R Y (-1)) :
    joinPath R (p : ℤ) (-1) (toAug R X p u) v =
      v (augEmpty Y) • augCast R (X ⊕ Y) (by omega : (p : ℤ) = (p : ℤ) + (-1) + 1)
        (toAug R (X ⊕ Y) p (regInl R p u)) := rfl

private theorem joinPath_negOne_toAug (R : Type*) [CommRing R] (q : ℕ)
    (u : AugmentedRegularSpace R X (-1)) (v : RegularPathSpace R Y q) :
    joinPath R (-1) (q : ℤ) u (toAug R Y q v) =
      u (augEmpty X) • augCast R (X ⊕ Y) (by omega : (q : ℤ) = (-1) + (q : ℤ) + 1)
        (toAug R (X ⊕ Y) q (regInr R q v)) := rfl

private theorem joinPath_toAug_toAug (R : Type*) [CommRing R] (p q : ℕ)
    (u : RegularPathSpace R X p) (v : RegularPathSpace R Y q) :
    joinPath R (p : ℤ) (q : ℤ) (toAug R X p u) (toAug R Y q v) =
      toAug R (X ⊕ Y) (p + q + 1) (regJoin R p q u v) := rfl

private theorem augBoundary_toAug_zero (R : Type*) [CommRing R] {V : Type*}
    (v : RegularPathSpace R V 0) :
    augBoundary R V ((0 : ℕ) : ℤ) (toAug R V 0 v) = augmentation R V v := rfl

private theorem augBoundary_toAug_succ (R : Type*) [CommRing R] {V : Type*} (p : ℕ)
    (v : RegularPathSpace R V (p + 1)) :
    augBoundary R V ((p + 1 : ℕ) : ℤ) (toAug R V (p + 1) v) =
      augCast R V (by omega : (p : ℤ) = ((p + 1 : ℕ) : ℤ) - 1)
        (toAug R V p (regularBoundary R V p v)) := rfl

private theorem int_cases_aug {R : Type*} [CommRing R] {V : Type*}
    {P : ∀ i : ℤ, AugmentedRegularSpace R V i → Prop}
    (hneg : ∀ i < -1, ∀ u, P i u)
    (hnegOne : ∀ u, P (-1) u)
    (hofNat : ∀ p : ℕ, ∀ u : RegularPathSpace R V p, P (p : ℤ) (toAug R V p u)) :
    ∀ i u, P i u := fun i u ↦ by
  cases i with
  | negSucc k =>
    cases k with
    | zero => exact hnegOne u
    | succ k' => exact hneg (Int.negSucc (k' + 1)) (by omega) u
  | ofNat p => exact hofNat p ((toAug R V p).symm u)

private theorem negOnePow_ofNat_smul {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (k : ℕ) (x : M) : ((k : ℤ).negOnePow : ℤˣ) • x = ((-1 : R) ^ k) • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, Int.negOnePow_succ, Units.neg_smul, ih, pow_succ',
      neg_one_mul, neg_smul]

private theorem isRegular_join_iff {a b : ℕ} {x : ElementaryPath X a} {y : ElementaryPath Y b} :
    (x.join y).IsRegular ↔ x.IsRegular ∧ y.IsRegular := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · rw [ElementaryPath.isRegular_iff] at h ⊢
    intro k
    have hk := h ⟨k.val, by omega⟩
    have ha := ElementaryPath.join_inl_part x y k.castSucc
    have hb := ElementaryPath.join_inl_part x y k.succ
    change (x.join y) ⟨k.val, by omega⟩ = .inl _ at ha
    change (x.join y) ⟨k.val + 1, by omega⟩ = .inl _ at hb
    change (x.join y) ⟨k.val, by omega⟩ ≠ (x.join y) ⟨k.val + 1, by omega⟩ at hk
    rw [ha, hb] at hk; exact fun heq ↦ hk (congrArg Sum.inl heq)
  · rw [ElementaryPath.isRegular_iff] at h ⊢
    intro l
    have hl := h ⟨a + 1 + l.val, by omega⟩
    have ha := ElementaryPath.join_inr_part x y l.castSucc
    have hb := ElementaryPath.join_inr_part x y l.succ
    change (x.join y) ⟨a + 1 + l.val, by omega⟩ = .inr _ at ha
    change (x.join y) ⟨a + 1 + (l.val + 1), by omega⟩ = .inr _ at hb
    have hidx : (⟨a + 1 + l.val, by omega⟩ : Fin (a + b + 1)).succ =
        ⟨a + 1 + (l.val + 1), by omega⟩ := Fin.ext (by dsimp; omega)
    have hcast : (⟨a + 1 + l.val, by omega⟩ : Fin (a + b + 1)).castSucc =
        ⟨a + 1 + l.val, by omega⟩ := rfl
    rw [hcast, hidx, ha, hb] at hl
    exact fun heq ↦ hl (congrArg Sum.inr heq)
  · rw [ElementaryPath.isRegular_iff] at hx hy ⊢
    intro k
    by_cases h1 : k.val < a
    · have ha := ElementaryPath.join_inl_part x y ⟨k.val, by omega⟩
      have hb := ElementaryPath.join_inl_part x y ⟨k.val + 1, by omega⟩
      change (x.join y) ⟨k.val, _⟩ ≠ (x.join y) ⟨k.val + 1, _⟩
      rw [ha, hb]; exact fun heq ↦ hx ⟨k.val, h1⟩ (Sum.inl.inj heq)
    · by_cases h2 : k.val = a
      · have ha := ElementaryPath.join_inl_part x y ⟨a, Nat.lt_succ_self a⟩
        have hb := ElementaryPath.join_inr_part x y (0 : Fin (b + 1))
        change (x.join y) ⟨k.val, _⟩ ≠ (x.join y) ⟨k.val + 1, _⟩
        rw [show (⟨k.val, _⟩ : Fin (a + b + 2)) = ⟨a, by omega⟩ from Fin.ext h2,
          show (⟨k.val + 1, _⟩ : Fin (a + b + 2)) = ⟨a + 1 + (0 : Fin (b + 1)).val, by omega⟩ from
            Fin.ext (by simp [h2]), ha, hb]
        exact Sum.inl_ne_inr
      · have ha := ElementaryPath.join_inr_part x y ⟨k.val - (a + 1), by omega⟩
        have hb := ElementaryPath.join_inr_part x y ⟨k.val - (a + 1) + 1, by omega⟩
        change (x.join y) ⟨k.val, _⟩ ≠ (x.join y) ⟨k.val + 1, _⟩
        rw [show (⟨k.val, _⟩ : Fin (a + b + 2)) = ⟨a + 1 + (k.val - (a + 1)), by omega⟩ from
            Fin.ext (by dsimp; omega),
          show (⟨k.val + 1, _⟩ : Fin (a + b + 2)) = ⟨a + 1 + (k.val - (a + 1) + 1), by omega⟩ from
            Fin.ext (by dsimp; omega), ha, hb]
        exact fun heq ↦ hy ⟨k.val - (a + 1), by omega⟩ (Sum.inr.inj heq)

private theorem regularPath_join_dropLast_zero {p : ℕ}
    (x : RegularPath X p) (y : RegularPath Y 0) :
    (x.join y).dropLast = x.inl := by
  apply RegularPath.ext; intro k
  rw [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply, RegularPath.inl_coe,
    ElementaryPath.inl_apply]
  exact ElementaryPath.join_inl_part x.val y.val k

private theorem regularPath_join_dropFirst_zero_apply {q : ℕ}
    (x : RegularPath X 0) (y : RegularPath Y q) (k : Fin (q + 1)) :
    (x.join y).dropFirst.val ⟨k.val, by omega⟩ = (y.inr (X := X)).val k := by
  rw [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply, RegularPath.inr_coe,
    ElementaryPath.inr_apply]
  have h' : (⟨k.val + 1, by omega⟩ : Fin (0 + q + 1 + 1)) = ⟨0 + 1 + k.val, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  change (x.val.join y.val) ⟨k.val + 1, by omega⟩ = .inr (y.val k)
  rw [h']; exact ElementaryPath.join_inr_part x.val y.val k

private theorem join_deleteAt_left {p q : ℕ} (x : ElementaryPath X (p + 1))
    (y : ElementaryPath Y q) (k : Fin (p + 2)) (m : Fin (p + q + 2)) :
    (x.join y).deleteAt ⟨k.val, by omega⟩ ⟨m.val, by omega⟩ =
      ((x.deleteAt k).join y) ⟨m.val, by omega⟩ := by
  rw [ElementaryPath.deleteAt_apply, ElementaryPath.join_apply, ElementaryPath.join_apply]
  by_cases hm : m.val ≤ p
  · have hlt : ((⟨k.val, by omega⟩ : Fin (p + 1 + q + 1 + 1)).succAbove ⟨m.val, by omega⟩).val =
        (k.succAbove ⟨m.val, by omega⟩).val := by
      by_cases hmk : m.val < k.val
      · have h1 : (⟨m.val, by omega⟩ : Fin (p + 1 + q + 1)).castSucc < ⟨k.val, by omega⟩ :=
          Fin.lt_def.mpr hmk
        have h2 : (⟨m.val, by omega⟩ : Fin (p + 1)).castSucc < k := Fin.lt_def.mpr hmk
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
      · have h1 : (⟨k.val, by omega⟩ : Fin (p + 1 + q + 1 + 1)) ≤
            (⟨m.val, by omega⟩ : Fin (p + 1 + q + 1)).castSucc := Fin.le_def.mpr (by simp; omega)
        have h2 : k ≤ (⟨m.val, by omega⟩ : Fin (p + 1)).castSucc :=
          Fin.le_def.mpr (by simp; omega)
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; rfl
    have hle1 : ((⟨k.val, by omega⟩ : Fin (p + 1 + q + 1 + 1)).succAbove ⟨m.val, by omega⟩).val ≤
        p + 1 := by
      rw [hlt]; exact Nat.le_of_lt_succ (k.succAbove _).isLt
    simp only [hle1, hm, ↓reduceDIte, ElementaryPath.deleteAt_apply]
    exact congrArg (fun idx ↦ Sum.inl (x idx)) (Fin.ext hlt)
  · have hge : (⟨k.val, by omega⟩ : Fin (p + 1 + q + 1 + 1)) ≤
        (⟨m.val, by omega⟩ : Fin (p + 1 + q + 1)).castSucc := Fin.le_def.mpr (by simp; omega)
    have hsuc : ((⟨k.val, by omega⟩ : Fin (p + 1 + q + 1 + 1)).succAbove ⟨m.val, by omega⟩).val =
        m.val + 1 := by
      rw [Fin.succAbove_of_le_castSucc _ _ hge, Fin.val_succ]
    have hnot : ¬ ((⟨k.val, by omega⟩ : Fin (p + 1 + q + 1 + 1)).succAbove ⟨m.val, by omega⟩).val ≤
        p + 1 := by
      rw [hsuc]; omega
    simp only [hnot, hm, ↓reduceDIte]
    exact congrArg (fun idx ↦ Sum.inr (y idx)) (Fin.ext (by dsimp; omega))

private theorem join_deleteAt_right {p q : ℕ} (x : ElementaryPath X p)
    (y : ElementaryPath Y (q + 1)) (l : Fin (q + 2)) (m : Fin (p + q + 2)) :
    (x.join y).deleteAt ⟨p + 1 + l.val, by omega⟩ ⟨m.val, by omega⟩ =
      (x.join (y.deleteAt l)) ⟨m.val, by omega⟩ := by
  rw [ElementaryPath.deleteAt_apply, ElementaryPath.join_apply, ElementaryPath.join_apply]
  by_cases hm : m.val ≤ p
  · have hlt : (⟨m.val, by omega⟩ : Fin (p + (q + 1) + 1)).castSucc <
        ⟨p + 1 + l.val, by omega⟩ := Fin.lt_def.mpr (by simp; omega)
    have hsuc : ((⟨p + 1 + l.val, by omega⟩ :
        Fin (p + (q + 1) + 1 + 1)).succAbove ⟨m.val, by omega⟩).val = m.val := by
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt, Fin.val_castSucc]
    have hle : ((⟨p + 1 + l.val, by omega⟩ :
        Fin (p + (q + 1) + 1 + 1)).succAbove ⟨m.val, by omega⟩).val ≤ p := by
      rw [hsuc]; exact hm
    simp only [hle, hm, ↓reduceDIte]
    exact congrArg (fun idx ↦ Sum.inl (x idx)) (Fin.ext hsuc)
  · have hsub : ((⟨p + 1 + l.val, by omega⟩ :
        Fin (p + (q + 1) + 1 + 1)).succAbove ⟨m.val, by omega⟩).val - (p + 1) =
        (l.succAbove ⟨m.val - (p + 1), by omega⟩).val ∧
      ¬ ((⟨p + 1 + l.val, by omega⟩ :
        Fin (p + (q + 1) + 1 + 1)).succAbove ⟨m.val, by omega⟩).val ≤ p := by
      by_cases hml : m.val < p + 1 + l.val
      · have h1 : (⟨m.val, by omega⟩ : Fin (p + (q + 1) + 1)).castSucc <
            ⟨p + 1 + l.val, by omega⟩ := Fin.lt_def.mpr hml
        have h2 : (⟨m.val - (p + 1), by omega⟩ : Fin (q + 1)).castSucc < l := by
          rw [Fin.lt_def, Fin.val_castSucc]
          exact Nat.sub_lt_left_of_lt_add (by omega) hml
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2,
          Fin.val_castSucc, Fin.val_castSucc]
        exact ⟨rfl, hm⟩
      · have h1 : (⟨p + 1 + l.val, by omega⟩ : Fin (p + (q + 1) + 1 + 1)) ≤
            (⟨m.val, by omega⟩ : Fin (p + (q + 1) + 1)).castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]; dsimp; omega
        have h2 : l ≤ (⟨m.val - (p + 1), by omega⟩ : Fin (q + 1)).castSucc := by
          rw [Fin.le_def, Fin.val_castSucc]; dsimp; omega
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2,
          Fin.val_succ, Fin.val_succ]
        exact ⟨by dsimp; omega, by dsimp; omega⟩
    simp only [hsub.2, hm, ↓reduceDIte, ElementaryPath.deleteAt_apply]
    exact congrArg (fun idx ↦ Sum.inr (y idx)) (Fin.ext hsub.1)

private theorem regularBoundary_regInl (R : Type*) [CommRing R] {p : ℕ}
    (u : RegularPathSpace R X (p + 1)) :
    regularBoundary R (X ⊕ Y) p (regInl R (p + 1) u) =
      regInl R p (regularBoundary R X p u) := by
  classical
  refine reg_lin_eq ((regularBoundary R (X ⊕ Y) p).comp (regInl R (p + 1)))
    ((regInl R p).comp (regularBoundary R X p)) (fun x ↦ ?_) u
  change regularBoundary R (X ⊕ Y) p (regInl R (p + 1) (regBasisElem R x)) =
    regInl R p (regularBoundary R X p (regBasisElem R x))
  rw [regInl_regBasisElem, regularBoundary_regBasisElem, regularBoundary_regBasisElem, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdel : (x.inl (Y := Y)).val.deleteAt k = (x.val.deleteAt k).inl := by
    ext m
    rw [ElementaryPath.deleteAt_apply, RegularPath.inl_coe, ElementaryPath.inl_apply,
      ElementaryPath.inl_apply, ElementaryPath.deleteAt_apply]
  have hiff : ((x.inl (Y := Y)).val.deleteAt k).IsRegular ↔ (x.val.deleteAt k).IsRegular := by
    rw [hdel, ElementaryPath.isRegular_iff, ElementaryPath.isRegular_iff]
    simp only [ElementaryPath.inl_apply]
    exact ⟨fun h m hm ↦ h m (congrArg Sum.inl hm), fun h m hm ↦ h m (Sum.inl.inj hm)⟩
  by_cases h1 : ((x.inl (Y := Y)).val.deleteAt k).IsRegular
  · have h2 : (x.val.deleteAt k).IsRegular := hiff.mp h1
    simp only [h1, h2, ↓reduceDIte, map_smul, regInl_regBasisElem]
    congr 1; exact congrArg (regBasisElem R) (RegularPath.ext fun m ↦ congrFun hdel m)
  · have h2 : ¬ (x.val.deleteAt k).IsRegular := fun h' ↦ h1 (hiff.mpr h')
    simp only [h1, h2, ↓reduceDIte, map_zero]

private theorem regularBoundary_regInr (R : Type*) [CommRing R] {q : ℕ}
    (v : RegularPathSpace R Y (q + 1)) :
    regularBoundary R (X ⊕ Y) q (regInr R (q + 1) v) =
      regInr R q (regularBoundary R Y q v) := by
  classical
  refine reg_lin_eq ((regularBoundary R (X ⊕ Y) q).comp (regInr R (q + 1)))
    ((regInr R q).comp (regularBoundary R Y q)) (fun y ↦ ?_) v
  change regularBoundary R (X ⊕ Y) q (regInr R (q + 1) (regBasisElem R y)) =
    regInr R q (regularBoundary R Y q (regBasisElem R y))
  rw [regInr_regBasisElem, regularBoundary_regBasisElem, regularBoundary_regBasisElem, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdel : (y.inr (X := X)).val.deleteAt k = (y.val.deleteAt k).inr := by
    ext m
    rw [ElementaryPath.deleteAt_apply, RegularPath.inr_coe, ElementaryPath.inr_apply,
      ElementaryPath.inr_apply, ElementaryPath.deleteAt_apply]
  have hiff : ((y.inr (X := X)).val.deleteAt k).IsRegular ↔ (y.val.deleteAt k).IsRegular := by
    rw [hdel, ElementaryPath.isRegular_iff, ElementaryPath.isRegular_iff]
    simp only [ElementaryPath.inr_apply]
    exact ⟨fun h m hm ↦ h m (congrArg Sum.inr hm), fun h m hm ↦ h m (Sum.inr.inj hm)⟩
  by_cases h1 : ((y.inr (X := X)).val.deleteAt k).IsRegular
  · have h2 : (y.val.deleteAt k).IsRegular := hiff.mp h1
    simp only [h1, h2, ↓reduceDIte, map_smul, regInr_regBasisElem]
    congr 1; exact congrArg (regBasisElem R) (RegularPath.ext fun m ↦ congrFun hdel m)
  · have h2 : ¬ (y.val.deleteAt k).IsRegular := fun h' ↦ h1 (hiff.mpr h')
    simp only [h1, h2, ↓reduceDIte, map_zero]

private theorem augCast_regBasisElem_of_ext {R : Type*} [CommRing R] {V : Type*} {a b : ℕ}
    (h : (a : ℤ) = (b : ℤ)) (α : RegularPath V a) (β : RegularPath V b)
    (hext : ∀ k : Fin (b + 1), α.val ⟨k.val, by omega⟩ = β.val k) :
    augCast R V h (toAug R V a (regBasisElem R α)) = toAug R V b (regBasisElem R β) := by
  have hab : a = b := Int.ofNat.inj h
  subst hab
  have heq : α = β := RegularPath.ext hext
  subst heq; rfl

private theorem augBoundary_regBasisElem_cast {R : Type*} [CommRing R] {V : Type*}
    {a b : ℕ} (hab : a = b) (γ : RegularPath V (a + 1)) :
    augBoundary R V (((a + 1 : ℕ) : ℤ)) (toAug R V (a + 1) (regBasisElem R γ)) =
      augCast R V (by omega : (b : ℤ) = ((a + 1 : ℕ) : ℤ) - 1)
        (toAug R V b (regularBoundary R V b (regBasisElem R ⟨γ.val ∘ Fin.cast (by rw [hab]),
          ElementaryPath.isRegular_iff.mpr fun k ↦
            (ElementaryPath.isRegular_iff.mp γ.property) ⟨k.val, by omega⟩⟩))) := by
  subst hab
  exact augBoundary_toAug_succ R a (regBasisElem R γ)

private theorem succAbove_val_congr {n₁ n₂ : ℕ} (hn : n₁ = n₂) (k m : ℕ)
    (hk₁ : k < n₁ + 1) (hm₁ : m < n₁) (hk₂ : k < n₂ + 1) (hm₂ : m < n₂) :
    ((⟨k, hk₁⟩ : Fin (n₁ + 1)).succAbove ⟨m, hm₁⟩).val =
      ((⟨k, hk₂⟩ : Fin (n₂ + 1)).succAbove ⟨m, hm₂⟩).val := by
  subst hn; rfl

private theorem regularBoundary_join_left (R : Type*) [CommRing R] {p q r : ℕ}
    (h : p + q + 1 = r) (x : RegularPath X (p + 1)) (y : RegularPath Y q)
    (xy : RegularPath (X ⊕ Y) (r + 1))
    (hxy : ∀ m : Fin (r + 2), xy.val m = (x.join y).val ⟨m.val, by omega⟩)
    {dec : ∀ k : Fin (p + 2), Decidable ((xy.val.deleteAt ⟨k.val, by omega⟩).IsRegular)} :
    (∑ k : Fin (p + 2),
      @dite _ ((xy.val.deleteAt ⟨k.val, by omega⟩).IsRegular) (dec k)
        (fun hr ↦ (-1 : R) ^ (k : ℕ) •
          toAug R (X ⊕ Y) r (regBasisElem R ⟨xy.val.deleteAt ⟨k.val, by omega⟩, hr⟩))
        (fun _ ↦ 0)) =
    augCast R (X ⊕ Y) (by omega : ((p + q + 1 : ℕ) : ℤ) = (r : ℤ))
      (toAug R (X ⊕ Y) (p + q + 1)
        (regJoin R p q (regularBoundary R X p (regBasisElem R x)) (regBasisElem R y))) := by
  classical
  rw [regularBoundary_regBasisElem, map_sum, LinearMap.sum_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hdel : ∀ m : Fin (p + q + 2),
      xy.val.deleteAt ⟨k.val, by omega⟩ ⟨m.val, by omega⟩ =
        ((x.val.deleteAt k).join y.val) ⟨m.val, by omega⟩ := fun m ↦ by
    have hidx : (⟨((⟨k.val, by omega⟩ : Fin (r + 2)).succAbove ⟨m.val, by omega⟩).val, by omega⟩ :
        Fin (p + 1 + q + 1 + 1)) =
        (⟨k.val, by omega⟩ : Fin (p + 1 + q + 1 + 1)).succAbove ⟨m.val, by omega⟩ :=
      Fin.ext (succAbove_val_congr (by omega) k.val m.val _ _ _ _)
    rw [ElementaryPath.deleteAt_apply, hxy, RegularPath.join_coe, hidx]
    exact (ElementaryPath.deleteAt_apply (q := (⟨k.val, by omega⟩ : Fin (p + 1 + q + 1 + 1)))
      (γ := x.val.join y.val) (k := ⟨m.val, by omega⟩)).symm.trans
      (join_deleteAt_left x.val y.val k m)
  have hiff : (xy.val.deleteAt ⟨k.val, by omega⟩).IsRegular ↔ (x.val.deleteAt k).IsRegular := by
    rw [ElementaryPath.isRegular_iff, ElementaryPath.isRegular_iff]
    refine ⟨fun hr m ↦ ?_, fun hr m ↦ ?_⟩
    · have hm := hr ⟨m.val, by omega⟩
      change xy.val.deleteAt ⟨k.val, _⟩ ⟨m.val, _⟩ ≠ xy.val.deleteAt ⟨k.val, _⟩ ⟨m.val + 1, _⟩ at hm
      rw [hdel ⟨m.val, by omega⟩, hdel ⟨m.val + 1, by omega⟩] at hm
      have h1 := ElementaryPath.join_inl_part (x.val.deleteAt k) y.val m.castSucc
      have h2 := ElementaryPath.join_inl_part (x.val.deleteAt k) y.val m.succ
      change ((x.val.deleteAt k).join y.val) ⟨m.val, _⟩ = .inl _ at h1
      change ((x.val.deleteAt k).join y.val) ⟨m.val + 1, _⟩ = .inl _ at h2
      rw [h1, h2] at hm; exact fun heq ↦ hm (congrArg Sum.inl heq)
    · have hr' := ElementaryPath.isRegular_iff.mp (isRegular_join_iff.mpr ⟨
        ElementaryPath.isRegular_iff.mpr hr, y.property⟩) ⟨m.val, by omega⟩
      change xy.val.deleteAt ⟨k.val, _⟩ ⟨m.val, _⟩ ≠ xy.val.deleteAt ⟨k.val, _⟩ ⟨m.val + 1, _⟩
      rw [hdel ⟨m.val, by omega⟩, hdel ⟨m.val + 1, by omega⟩]; exact hr'
  let k' : Fin (r + 2) := ⟨k.val, by omega⟩
  by_cases h1 : (xy.val.deleteAt k').IsRegular
  · have h2 : (x.val.deleteAt k).IsRegular := hiff.mp h1
    simp only [k', h1, h2, ↓reduceDIte, map_smul, LinearMap.smul_apply, regJoin_regBasisElem]
    exact congrArg ((-1 : R) ^ (k : ℕ) • ·)
      (augCast_regBasisElem_of_ext (R := R) (by omega)
        ⟨(x.val.deleteAt k).join y.val, isRegular_join_iff.mpr ⟨h2, y.property⟩⟩
        ⟨xy.val.deleteAt ⟨k.val, by omega⟩, h1⟩ fun m ↦ (hdel ⟨m.val, by omega⟩).symm).symm
  · have h2 : ¬ (x.val.deleteAt k).IsRegular := fun hr ↦ h1 (hiff.mpr hr)
    simp only [k', h1, h2, ↓reduceDIte, map_zero, LinearMap.zero_apply]

private theorem regularBoundary_join_right (R : Type*) [CommRing R] {p q r : ℕ}
    (h : p + q + 1 = r) (x : RegularPath X p) (y : RegularPath Y (q + 1))
    (xy : RegularPath (X ⊕ Y) (r + 1))
    (hxy : ∀ m : Fin (r + 2), xy.val m = (x.join y).val ⟨m.val, by omega⟩)
    {dec : ∀ l : Fin (q + 2), Decidable ((xy.val.deleteAt ⟨p + 1 + l.val, by omega⟩).IsRegular)} :
    (∑ l : Fin (q + 2),
      @dite _ ((xy.val.deleteAt ⟨p + 1 + l.val, by omega⟩).IsRegular) (dec l)
        (fun hr ↦ (-1 : R) ^ (p + 1 + l.val) •
          toAug R (X ⊕ Y) r (regBasisElem R ⟨xy.val.deleteAt ⟨p + 1 + l.val, by omega⟩, hr⟩))
        (fun _ ↦ 0)) =
    (-1 : R) ^ (p + 1) • augCast R (X ⊕ Y) (by omega : ((p + q + 1 : ℕ) : ℤ) = (r : ℤ))
      (toAug R (X ⊕ Y) (p + q + 1)
        (regJoin R p q (regBasisElem R x) (regularBoundary R Y q (regBasisElem R y)))) := by
  classical
  rw [regularBoundary_regBasisElem, map_sum, map_sum, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hdel : ∀ m : Fin (p + q + 2),
      xy.val.deleteAt ⟨p + 1 + l.val, by omega⟩ ⟨m.val, by omega⟩ =
        (x.val.join (y.val.deleteAt l)) ⟨m.val, by omega⟩ := fun m ↦ by
    have hidx : (⟨((⟨p + 1 + l.val, by omega⟩ : Fin (r + 2)).succAbove ⟨m.val, by omega⟩).val,
        by omega⟩ : Fin (p + (q + 1) + 1 + 1)) =
        (⟨p + 1 + l.val, by omega⟩ : Fin (p + (q + 1) + 1 + 1)).succAbove ⟨m.val, by omega⟩ :=
      Fin.ext (succAbove_val_congr (by omega) (p + 1 + l.val) m.val _ _ _ _)
    rw [ElementaryPath.deleteAt_apply, hxy, RegularPath.join_coe, hidx]
    exact (ElementaryPath.deleteAt_apply
        (q := (⟨p + 1 + l.val, by omega⟩ : Fin (p + (q + 1) + 1 + 1)))
      (γ := x.val.join y.val) (k := ⟨m.val, by omega⟩)).symm.trans
      (join_deleteAt_right x.val y.val l m)
  have hiff : (xy.val.deleteAt ⟨p + 1 + l.val, by omega⟩).IsRegular ↔
      (y.val.deleteAt l).IsRegular := by
    rw [ElementaryPath.isRegular_iff, ElementaryPath.isRegular_iff]
    refine ⟨fun hr m ↦ ?_, fun hr m ↦ ?_⟩
    · have hm := hr ⟨p + 1 + m.val, by omega⟩
      change xy.val.deleteAt ⟨p + 1 + l.val, _⟩ ⟨p + 1 + m.val, _⟩ ≠
        xy.val.deleteAt ⟨p + 1 + l.val, _⟩ ⟨p + 1 + m.val + 1, _⟩ at hm
      rw [hdel ⟨p + 1 + m.val, by omega⟩, hdel ⟨p + 1 + m.val + 1, by omega⟩] at hm
      have h1 := ElementaryPath.join_inr_part x.val (y.val.deleteAt l) m.castSucc
      have h2 := ElementaryPath.join_inr_part x.val (y.val.deleteAt l) m.succ
      change (x.val.join (y.val.deleteAt l)) ⟨p + 1 + m.val, _⟩ = .inr _ at h1
      change (x.val.join (y.val.deleteAt l)) ⟨p + 1 + m.val + 1, _⟩ = .inr _ at h2
      rw [h1, h2] at hm; exact fun heq ↦ hm (congrArg Sum.inr heq)
    · have hr' := ElementaryPath.isRegular_iff.mp (isRegular_join_iff.mpr ⟨x.property,
        ElementaryPath.isRegular_iff.mpr hr⟩) ⟨m.val, by omega⟩
      change xy.val.deleteAt ⟨p + 1 + l.val, _⟩ ⟨m.val, _⟩ ≠
        xy.val.deleteAt ⟨p + 1 + l.val, _⟩ ⟨m.val + 1, _⟩
      rw [hdel ⟨m.val, by omega⟩, hdel ⟨m.val + 1, by omega⟩]; exact hr'
  let l' : Fin (r + 2) := ⟨p + 1 + l.val, by omega⟩
  by_cases h1 : (xy.val.deleteAt l').IsRegular
  · have h2 : (y.val.deleteAt l).IsRegular := hiff.mp h1
    simp only [l', h1, h2, ↓reduceDIte, map_smul, regJoin_regBasisElem]
    rw [pow_add (a := (-1 : R)) (p + 1) l.val, ← smul_smul]
    exact congrArg (((-1 : R) ^ (p + 1)) • ((-1 : R) ^ (l : ℕ)) • ·)
      (augCast_regBasisElem_of_ext (R := R) (by omega)
        (x.join ⟨y.val.deleteAt l, h2⟩)
        ⟨xy.val.deleteAt ⟨p + 1 + l.val, by omega⟩, h1⟩
        fun m ↦ (hdel ⟨m.val, by omega⟩).symm).symm
  · have h2 : ¬ (y.val.deleteAt l).IsRegular := fun hr ↦ h1 (hiff.mpr hr)
    simp only [l', h1, h2, ↓reduceDIte, map_zero, smul_zero]

private theorem augBoundary_joinPath_ofNat_ofNat (R : Type*) [CommRing R] (p q : ℕ)
    (x : RegularPath X p) (y : RegularPath Y q) :
    augBoundary R (X ⊕ Y) ((p : ℤ) + (q : ℤ) + 1)
        (joinPath R (p : ℤ) (q : ℤ) (toAug R X p (regBasisElem R x))
          (toAug R Y q (regBasisElem R y))) =
      augCast R (X ⊕ Y) (by omega) (joinPath R ((p : ℤ) - 1) (q : ℤ)
        (augBoundary R X (p : ℤ) (toAug R X p (regBasisElem R x)))
        (toAug R Y q (regBasisElem R y))) +
      ((p : ℤ) + 1).negOnePow • augCast R (X ⊕ Y) (by omega)
        (joinPath R (p : ℤ) ((q : ℤ) - 1) (toAug R X p (regBasisElem R x))
          (augBoundary R Y (q : ℤ) (toAug R Y q (regBasisElem R y)))) := by
  classical
  rw [joinPath_toAug_toAug, regJoin_regBasisElem]
  cases p with
  | zero =>
    have hx0 : augBoundary R X ((0 : ℕ) : ℤ) (toAug R X 0 (regBasisElem R x)) =
        augEmptyElem R X := by
      rw [augBoundary_toAug_zero, augmentation_regBasisElem]
    have hjoin : joinPath R (((0 : ℕ) : ℤ) - 1) (q : ℤ) (augEmptyElem R X)
        (toAug R Y q (regBasisElem R y)) =
        joinPath R (-1) (q : ℤ) (augEmptyElem R X) (toAug R Y q (regBasisElem R y)) := rfl
    rw [hx0, hjoin, joinPath_negOne_toAug, augEmptyElem_apply, one_smul, regInr_regBasisElem]
    cases q with
    | zero =>
      have hy0 : augBoundary R Y ((0 : ℕ) : ℤ) (toAug R Y 0 (regBasisElem R y)) =
          augEmptyElem R Y := by
        rw [augBoundary_toAug_zero, augmentation_regBasisElem]
      have hjoin0 : joinPath R ((0 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1)
          (toAug R X 0 (regBasisElem R x)) (augEmptyElem R Y) =
          joinPath R ((0 : ℕ) : ℤ) (-1) (toAug R X 0 (regBasisElem R x)) (augEmptyElem R Y) :=
        rfl
      have h01 : (((0 : ℕ) : ℤ) + 1).negOnePow = (-1 : ℤˣ) := by decide
      rw [hy0, hjoin0, joinPath_toAug_negOne, augEmptyElem_apply, one_smul, regInl_regBasisElem,
        augCast_cast, augCast_cast, h01, Units.neg_smul, ← sub_eq_add_neg]
      have hbd := augBoundary_toAug_succ R 0 (regBasisElem R (x.join y))
      change augBoundary R (X ⊕ Y) (((0 + 1 : ℕ) : ℤ))
          (toAug R (X ⊕ Y) (0 + 0 + 1) (regBasisElem R (x.join y))) = _
      rw [hbd, regularBoundary_regBasisElem_zero, regularPath_join_dropLast_zero,
        show (x.join y).dropFirst = y.inr from RegularPath.ext fun k ↦
          regularPath_join_dropFirst_zero_apply x y k, map_sub]
      simp
    | succ q' =>
      have hy1 := augBoundary_toAug_succ R q' (regBasisElem R y)
      let xy' : RegularPath (X ⊕ Y) (q' + 2) :=
        ⟨(x.join y).val ∘ Fin.cast (by omega), ElementaryPath.isRegular_iff.mpr fun k ↦
          (ElementaryPath.isRegular_iff.mp (x.join y).property) ⟨k.val, by omega⟩⟩
      have hbd := augBoundary_regBasisElem_cast (R := R) (by omega : 0 + (q' + 1) = q' + 1)
        (x.join y)
      change augBoundary R (X ⊕ Y) (((0 + (q' + 1) + 1 : ℕ) : ℤ))
          (toAug R (X ⊕ Y) (0 + (q' + 1) + 1) (regBasisElem R (x.join y))) = _
      rw [hbd, hy1, joinPath_augCast_right, joinPath_toAug_toAug, augCast_cast, augCast_cast,
        augCast_units_smul, show (((0 : ℕ) : ℤ) + 1) = (1 : ℕ) by rfl,
        negOnePow_ofNat_smul (R := R) 1,
        regularBoundary_regBasisElem (R := R) (γ := xy'), map_sum]
      have hsum :
          (∑ m : Fin (q' + 3),
            toAug R (X ⊕ Y) (q' + 1)
              (if hr : (xy'.val.deleteAt m).IsRegular then
                (-1 : R) ^ (m : ℕ) • regBasisElem R ⟨xy'.val.deleteAt m, hr⟩ else 0)) =
          toAug R (X ⊕ Y) (q' + 1) (regBasisElem R (y.inr (X := X))) +
          ∑ l : Fin (q' + 2),
            if hr : (xy'.val.deleteAt ⟨0 + 1 + l.val, by omega⟩).IsRegular then
              (-1 : R) ^ (0 + 1 + l.val) • toAug R (X ⊕ Y) (q' + 1)
                (regBasisElem R ⟨xy'.val.deleteAt ⟨0 + 1 + l.val, by omega⟩, hr⟩) else 0 := by
        rw [Fin.sum_univ_succ]
        refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun l _ ↦ ?_)
        · have hdel : xy'.val.deleteAt 0 = (y.inr (X := X)).val := by
            ext k
            rw [ElementaryPath.deleteAt_apply]
            have h' := regularPath_join_dropFirst_zero_apply x y k
            rw [RegularPath.dropFirst_coe, ElementaryPath.dropFirst_apply] at h'
            exact h'
          have hreg : (xy'.val.deleteAt 0).IsRegular := by
            rw [hdel]; exact (y.inr (X := X)).property
          simp only [hreg, ↓reduceDIte, Fin.val_zero, pow_zero, one_smul]
          exact congrArg (fun γ ↦ toAug R (X ⊕ Y) (q' + 1) (regBasisElem R γ))
            (RegularPath.ext (congrFun hdel))
        · have hl : l.succ = (⟨0 + 1 + l.val, by omega⟩ : Fin (q' + 3)) :=
            Fin.ext (by dsimp; omega)
          rw [hl]
          by_cases hr : (xy'.val.deleteAt ⟨0 + 1 + l.val, by omega⟩).IsRegular
          · simp only [hr, ↓reduceDIte, map_smul]
          · simp only [hr, ↓reduceDIte, map_zero]
      rw [hsum, map_add, regularBoundary_join_right (R := R) (by omega : 0 + q' + 1 = q' + 1)
        x y xy' (fun _ ↦ rfl), map_smul, augCast_cast]
      congr 1; simp [show (0 : ℕ) + 1 = 1 by rfl]
  | succ p' =>
    have hx1 := augBoundary_toAug_succ R p' (regBasisElem R x)
    rw [hx1, joinPath_augCast_left]
    cases q with
    | zero =>
      have hy0 : augBoundary R Y ((0 : ℕ) : ℤ) (toAug R Y 0 (regBasisElem R y)) =
          augEmptyElem R Y := by
        rw [augBoundary_toAug_zero, augmentation_regBasisElem]
      have hjoin : joinPath R ((p' + 1 : ℕ) : ℤ) (((0 : ℕ) : ℤ) - 1)
          (toAug R X (p' + 1) (regBasisElem R x)) (augEmptyElem R Y) =
          joinPath R ((p' + 1 : ℕ) : ℤ) (-1)
            (toAug R X (p' + 1) (regBasisElem R x)) (augEmptyElem R Y) := rfl
      let xy' : RegularPath (X ⊕ Y) (p' + 2) :=
        ⟨(x.join y).val ∘ Fin.cast (by omega), ElementaryPath.isRegular_iff.mpr fun k ↦
          (ElementaryPath.isRegular_iff.mp (x.join y).property) ⟨k.val, by omega⟩⟩
      have hbd := augBoundary_regBasisElem_cast (R := R) (by omega : p' + 1 + 0 = p' + 1)
        (x.join y)
      change augBoundary R (X ⊕ Y) (((p' + 1 + 0 + 1 : ℕ) : ℤ))
          (toAug R (X ⊕ Y) (p' + 1 + 0 + 1) (regBasisElem R (x.join y))) = _
      rw [hbd, hy0, hjoin, joinPath_toAug_toAug, joinPath_toAug_negOne, augEmptyElem_apply,
        one_smul, regInl_regBasisElem, augCast_cast, augCast_cast, augCast_units_smul,
        show (((p' + 1 : ℕ) : ℤ) + 1) = (((p' + 2 : ℕ) : ℤ)) by omega,
        negOnePow_ofNat_smul (R := R) (p' + 2),
        regularBoundary_regBasisElem (R := R) (γ := xy'), map_sum]
      have hsum :
          (∑ m : Fin (p' + 3),
            toAug R (X ⊕ Y) (p' + 1)
              (if hr : (xy'.val.deleteAt m).IsRegular then
                (-1 : R) ^ (m : ℕ) • regBasisElem R ⟨xy'.val.deleteAt m, hr⟩ else 0)) =
          (∑ k : Fin (p' + 2),
            if hr : (xy'.val.deleteAt ⟨k.val, by omega⟩).IsRegular then
              (-1 : R) ^ (k : ℕ) • toAug R (X ⊕ Y) (p' + 1)
                (regBasisElem R ⟨xy'.val.deleteAt ⟨k.val, by omega⟩, hr⟩) else 0) +
          (-1 : R) ^ (p' + 2) • toAug R (X ⊕ Y) (p' + 1) (regBasisElem R (x.inl (Y := Y))) := by
        rw [Fin.sum_univ_castSucc]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_
        · have hk : k.castSucc = (⟨k.val, by omega⟩ : Fin (p' + 3)) := rfl
          rw [hk]
          by_cases hr : (xy'.val.deleteAt ⟨k.val, by omega⟩).IsRegular
          · simp only [hr, ↓reduceDIte, map_smul]
          · simp only [hr, ↓reduceDIte, map_zero]
        · have hdel : xy'.val.deleteAt (Fin.last (p' + 2)) = (x.inl (Y := Y)).val := by
            ext k
            rw [ElementaryPath.deleteAt_apply]
            have h' := congrArg (fun γ : RegularPath (X ⊕ Y) (p' + 1) ↦ γ.val k)
              (regularPath_join_dropLast_zero x y)
            rw [RegularPath.dropLast_coe, ElementaryPath.dropLast_apply] at h'
            have hsuc : (Fin.last (p' + 2)).succAbove k = k.castSucc :=
              congrFun Fin.succAbove_last k
            rw [hsuc]; exact h'
          have hreg : (xy'.val.deleteAt (Fin.last (p' + 2))).IsRegular := by
            rw [hdel]; exact (x.inl (Y := Y)).property
          simp only [hreg, ↓reduceDIte, Fin.val_last, map_smul]
          congr 2; exact congrArg (fun γ ↦ toAug R (X ⊕ Y) (p' + 1) (regBasisElem R γ))
            (RegularPath.ext (congrFun hdel))
      rw [hsum, map_add,
        regularBoundary_join_left (R := R) (p := p') (q := 0) (r := p' + 1)
          (by omega) x y xy' (fun _ ↦ rfl),
        map_smul, augCast_cast]
    | succ q' =>
      have hy1 := augBoundary_toAug_succ R q' (regBasisElem R y)
      let xy' : RegularPath (X ⊕ Y) (p' + q' + 3) :=
        ⟨(x.join y).val ∘ Fin.cast (by omega), ElementaryPath.isRegular_iff.mpr fun k ↦
          (ElementaryPath.isRegular_iff.mp (x.join y).property) ⟨k.val, by omega⟩⟩
      have hbd := augBoundary_regBasisElem_cast (R := R)
        (by omega : p' + 1 + (q' + 1) = p' + q' + 2) (x.join y)
      change augBoundary R (X ⊕ Y) (((p' + 1 + (q' + 1) + 1 : ℕ) : ℤ))
          (toAug R (X ⊕ Y) (p' + 1 + (q' + 1) + 1) (regBasisElem R (x.join y))) = _
      rw [hbd, hy1, joinPath_augCast_right, joinPath_toAug_toAug, joinPath_toAug_toAug,
        augCast_cast, augCast_cast, augCast_units_smul,
        show (((p' + 1 : ℕ) : ℤ) + 1) = (((p' + 2 : ℕ) : ℤ)) by omega,
        negOnePow_ofNat_smul (R := R) (p' + 2),
        regularBoundary_regBasisElem (R := R) (γ := xy'), map_sum]
      have hsum :
          (∑ m : Fin (p' + q' + 4),
            toAug R (X ⊕ Y) (p' + q' + 2)
              (if hr : (xy'.val.deleteAt m).IsRegular then
                (-1 : R) ^ (m : ℕ) • regBasisElem R ⟨xy'.val.deleteAt m, hr⟩ else 0)) =
          (∑ k : Fin (p' + 2),
            if hr : (xy'.val.deleteAt ⟨k.val, by omega⟩).IsRegular then
              (-1 : R) ^ (k : ℕ) • toAug R (X ⊕ Y) (p' + q' + 2)
                (regBasisElem R ⟨xy'.val.deleteAt ⟨k.val, by omega⟩, hr⟩) else 0) +
          ∑ l : Fin (q' + 2),
            if hr : (xy'.val.deleteAt ⟨p' + 1 + 1 + l.val, by omega⟩).IsRegular then
              (-1 : R) ^ (p' + 1 + 1 + l.val) • toAug R (X ⊕ Y) (p' + q' + 2)
                (regBasisElem R ⟨xy'.val.deleteAt ⟨p' + 1 + 1 + l.val, by omega⟩, hr⟩) else 0 := by
        let f : Fin (p' + q' + 4) → AugmentedRegularSpace R (X ⊕ Y) (p' + q' + 2) :=
          fun m ↦ toAug R (X ⊕ Y) (p' + q' + 2)
            (if hr : (xy'.val.deleteAt m).IsRegular then
              (-1 : R) ^ (m : ℕ) • regBasisElem R ⟨xy'.val.deleteAt m, hr⟩ else 0)
        let g : Fin ((p' + 2) + (q' + 2)) → AugmentedRegularSpace R (X ⊕ Y) (p' + q' + 2) :=
          fun m ↦ if hr : (xy'.val.deleteAt ⟨m.val, by omega⟩).IsRegular then
            (-1 : R) ^ (m : ℕ) • toAug R (X ⊕ Y) (p' + q' + 2)
              (regBasisElem R ⟨xy'.val.deleteAt ⟨m.val, by omega⟩, hr⟩) else 0
        let e : Fin (p' + q' + 4) ≃ Fin ((p' + 2) + (q' + 2)) := finCongr (by omega)
        have heq : (∑ m, f m) = ∑ m, g m :=
          Fintype.sum_equiv e f g fun m ↦ by
            have hm_eq : (⟨(e m).val, by omega⟩ : Fin (p' + q' + 4)) = m := Fin.ext rfl
            dsimp only [f, g]
            rw [hm_eq]
            by_cases hr : (xy'.val.deleteAt m).IsRegular
            · simp only [hr, ↓reduceDIte, map_smul]; rfl
            · simp only [hr, ↓reduceDIte, map_zero]
        change (∑ m, f m) = _
        rw [heq, Fin.sum_univ_add]
        refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun l _ ↦ ?_)
        have hidx : (⟨(Fin.natAdd (p' + 2) l).val, by omega⟩ : Fin (p' + q' + 4)) =
            ⟨p' + 1 + 1 + l.val, by omega⟩ := Fin.ext (by simp)
        dsimp only [g]
        rw [hidx]
        simp only [Fin.val_natAdd, show p' + 2 + l.val = p' + 1 + 1 + l.val by omega]
      rw [hsum, map_add,
        regularBoundary_join_left (R := R) (by omega : p' + (q' + 1) + 1 = p' + q' + 2)
          x y xy' (fun _ ↦ rfl),
        regularBoundary_join_right (R := R) (by omega : (p' + 1) + q' + 1 = p' + q' + 2)
          x y xy' (fun _ ↦ rfl),
        map_smul, map_smul, augCast_cast, augCast_cast]

/-- Graded Leibniz boundary rule for `joinPath`:
$\partial(u \ast v) = (\partial u) \ast v + (-1)^{i+1}\, u \ast (\partial v)$
for all `i, j : ℤ`. -/
theorem augBoundary_joinPath (R : Type*) [CommRing R] {X : Type u} {Y : Type v}
    (i j : ℤ) (u : AugmentedRegularSpace R X i) (v : AugmentedRegularSpace R Y j) :
    augBoundary R (X ⊕ Y) (i + j + 1) (joinPath R i j u v) =
      augCast R (X ⊕ Y) (by omega) (joinPath R (i - 1) j (augBoundary R X i u) v) +
      (i + 1).negOnePow • augCast R (X ⊕ Y) (by omega)
        (joinPath R i (j - 1) u (augBoundary R Y j v)) := by
  induction i, u using int_cases_aug with
  | hneg i hi u =>
    rw [joinPath_lt_negOne_left R hi, map_zero]
    have : IsEmpty (AugPath X i) := isEmpty_augPath_of_lt_negOne hi
    have hu : u = 0 := Finsupp.ext fun x ↦ isEmptyElim x
    rw [hu, map_zero, map_zero, LinearMap.zero_apply, map_zero, map_zero, LinearMap.zero_apply,
      map_zero, smul_zero, add_zero]
  | hnegOne u =>
    have hu0 : augBoundary R X (-1) u = 0 := augBoundary_negOne_eq R u
    have h0 : ((-1 : ℤ) + 1).negOnePow = 1 := by decide
    rw [hu0, map_zero, LinearMap.zero_apply, map_zero, zero_add, h0, one_smul]
    induction j, v using int_cases_aug with
    | hneg j hj v =>
      rw [joinPath_lt_negOne_right R hj, map_zero]
      have : IsEmpty (AugPath Y j) := isEmpty_augPath_of_lt_negOne hj
      have hv : v = 0 := Finsupp.ext fun y ↦ isEmptyElim y
      rw [hv, map_zero, map_zero, map_zero]
    | hnegOne v =>
      have hzero : augBoundary R (X ⊕ Y) (-1 + -1 + 1) (augEmptyElem R (X ⊕ Y)) = 0 := rfl
      rw [augBoundary_negOne_eq R v, map_zero, map_zero, joinPath_negOne_negOne, map_smul,
        hzero, smul_zero]
    | hofNat q v =>
      cases q with
      | zero =>
        have hrhs : joinPath R (-1) (((0 : ℕ) : ℤ) - 1) u
            (augBoundary R Y ((0 : ℕ) : ℤ) (toAug R Y 0 v)) =
            joinPath R (-1) (-1) u (augmentation R Y v) := rfl
        rw [joinPath_negOne_toAug, map_smul,
          augBoundary_augCast R (by omega : ((0 : ℕ) : ℤ) = (-1 : ℤ) + ((0 : ℕ) : ℤ) + 1),
          augBoundary_toAug_zero, hrhs, joinPath_negOne_negOne, ← map_smul]
        congr 1; rw [mul_smul]; congr 1
        have hlin : (augmentation R (X ⊕ Y)).comp (regInr (X := X) (Y := Y) R 0) =
            ((Finsupp.lsingle (augEmpty (X ⊕ Y))).comp
              ((FunLike.evalLinearMap R _ (augEmpty Y)).comp (augmentation R Y))) := by
          refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, FunLike.evalLinearMap_apply]
          rw [← regBasisElem_def, regInr_regBasisElem, augmentation_regBasisElem,
            augmentation_regBasisElem, augEmptyElem_apply, augEmptyElem_def, augBasisElem_def]
        have hv := LinearMap.congr_fun hlin v
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, FunLike.evalLinearMap_apply] at hv
        rw [hv, augEmptyElem_def, augBasisElem_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      | succ q' =>
        rw [joinPath_negOne_toAug, map_smul,
          augBoundary_augCast R
            (by omega : ((q' + 1 : ℕ) : ℤ) = (-1 : ℤ) + ((q' + 1 : ℕ) : ℤ) + 1),
          augBoundary_toAug_succ, augBoundary_toAug_succ, joinPath_augCast_right,
          joinPath_negOne_toAug, augCast_cast, augCast_cast, map_smul]
        congr 1
        rw [regularBoundary_regInr, augCast_cast]
  | hofNat p u =>
    induction j, v using int_cases_aug with
    | hneg j hj v =>
      rw [joinPath_lt_negOne_right R hj, map_zero]
      have : IsEmpty (AugPath Y j) := isEmpty_augPath_of_lt_negOne hj
      have hv : v = 0 := Finsupp.ext fun y ↦ isEmptyElim y
      rw [hv, map_zero, map_zero, map_zero, map_zero, map_zero, smul_zero, add_zero]
    | hnegOne v =>
      have hv0 : augBoundary R Y (-1) v = 0 := augBoundary_negOne_eq R v
      rw [hv0, map_zero, map_zero, smul_zero, add_zero]
      cases p with
      | zero =>
        have hrhs : joinPath R (((0 : ℕ) : ℤ) - 1) (-1)
            (augBoundary R X ((0 : ℕ) : ℤ) (toAug R X 0 u)) v =
            joinPath R (-1) (-1) (augmentation R X u) v := rfl
        rw [joinPath_toAug_negOne, map_smul,
          augBoundary_augCast R (by omega : ((0 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) + (-1 : ℤ) + 1),
          augBoundary_toAug_zero, hrhs, joinPath_negOne_negOne, ← map_smul]
        congr 1; rw [mul_comm, mul_smul]; congr 1
        have hlin : (augmentation R (X ⊕ Y)).comp (regInl (X := X) (Y := Y) R 0) =
            ((Finsupp.lsingle (augEmpty (X ⊕ Y))).comp
              ((FunLike.evalLinearMap R _ (augEmpty X)).comp (augmentation R X))) := by
          refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
          simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, FunLike.evalLinearMap_apply]
          rw [← regBasisElem_def, regInl_regBasisElem, augmentation_regBasisElem,
            augmentation_regBasisElem, augEmptyElem_apply, augEmptyElem_def, augBasisElem_def]
        have hu := LinearMap.congr_fun hlin u
        simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, FunLike.evalLinearMap_apply] at hu
        rw [hu, augEmptyElem_def, augBasisElem_def, Finsupp.smul_single, smul_eq_mul, mul_one]
      | succ p' =>
        rw [joinPath_toAug_negOne, map_smul,
          augBoundary_augCast R
            (by omega : ((p' + 1 : ℕ) : ℤ) = ((p' + 1 : ℕ) : ℤ) + (-1 : ℤ) + 1),
          augBoundary_toAug_succ, augBoundary_toAug_succ, joinPath_augCast_left,
          joinPath_toAug_negOne, augCast_cast, augCast_cast, map_smul]
        congr 1
        rw [regularBoundary_regInl, augCast_cast]
    | hofNat q v =>
      let L : RegularPathSpace R X p →ₗ[R] RegularPathSpace R Y q →ₗ[R]
          AugmentedRegularSpace R (X ⊕ Y) ((p : ℤ) + (q : ℤ) + 1 - 1) :=
        LinearMap.mk₂ R
          (fun u' v' ↦ augBoundary R (X ⊕ Y) ((p : ℤ) + (q : ℤ) + 1)
            (joinPath R (p : ℤ) (q : ℤ) (toAug R X p u') (toAug R Y q v')))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply])
          (fun _ _ _ ↦ by simp only [map_smul, LinearMap.smul_apply])
          (fun _ _ _ ↦ by simp only [map_add])
          (fun _ _ _ ↦ by simp only [map_smul])
      let R' : RegularPathSpace R X p →ₗ[R] RegularPathSpace R Y q →ₗ[R]
          AugmentedRegularSpace R (X ⊕ Y) ((p : ℤ) + (q : ℤ) + 1 - 1) :=
        LinearMap.mk₂ R
          (fun u' v' ↦ augCast R (X ⊕ Y) (by omega) (joinPath R ((p : ℤ) - 1) (q : ℤ)
              (augBoundary R X (p : ℤ) (toAug R X p u')) (toAug R Y q v')) +
            ((p : ℤ) + 1).negOnePow • augCast R (X ⊕ Y) (by omega)
              (joinPath R (p : ℤ) ((q : ℤ) - 1) (toAug R X p u')
                (augBoundary R Y (q : ℤ) (toAug R Y q v'))))
          (fun _ _ _ ↦ by simp only [map_add, LinearMap.add_apply, smul_add]; abel)
          (fun c _ _ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add]; rw [smul_comm c])
          (fun _ _ _ ↦ by simp only [map_add, smul_add]; abel)
          (fun c _ _ ↦ by simp only [map_smul, smul_add]; rw [smul_comm c])
      have hLR : L = R' := Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <|
        Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring <| by
          change L (Finsupp.single x 1) (Finsupp.single y 1) =
            R' (Finsupp.single x 1) (Finsupp.single y 1)
          rw [← regBasisElem_def, ← regBasisElem_def]
          exact augBoundary_joinPath_ofNat_ofNat R p q x y
      exact LinearMap.congr_fun (LinearMap.congr_fun hLR u) v

private theorem aug_quad_prop {R V₁ V₂ : Type*} [CommRing R] {i j : ℤ}
    {P : AugmentedRegularSpace R V₁ i → AugmentedRegularSpace R V₂ j →
      AugmentedRegularSpace R V₁ i → AugmentedRegularSpace R V₂ j → Prop}
    (h0 : ∀ u₁ u₂ v₁ v₂, u₁ = 0 ∨ u₂ = 0 ∨ v₁ = 0 ∨ v₂ = 0 → P u₁ u₂ v₁ v₂)
    (hadd₁ : ∀ a₁ a₂ u₂ v₁ v₂, P a₁ u₂ v₁ v₂ → P a₂ u₂ v₁ v₂ → P (a₁ + a₂) u₂ v₁ v₂)
    (hadd₂ : ∀ u₁ b₁ b₂ v₁ v₂, P u₁ b₁ v₁ v₂ → P u₁ b₂ v₁ v₂ → P u₁ (b₁ + b₂) v₁ v₂)
    (hadd₃ : ∀ u₁ u₂ c₁ c₂ v₂, P u₁ u₂ c₁ v₂ → P u₁ u₂ c₂ v₂ → P u₁ u₂ (c₁ + c₂) v₂)
    (hadd₄ : ∀ u₁ u₂ v₁ d₁ d₂, P u₁ u₂ v₁ d₁ → P u₁ u₂ v₁ d₂ → P u₁ u₂ v₁ (d₁ + d₂))
    (hsmul : ∀ (r₁ r₂ s₁ s₂ : R) x₁ y₁ x₂ y₂,
      P (r₁ • augBasisElem R x₁) (r₂ • augBasisElem R y₁)
        (s₁ • augBasisElem R x₂) (s₂ • augBasisElem R y₂))
    (u₁ : AugmentedRegularSpace R V₁ i) (u₂ : AugmentedRegularSpace R V₂ j)
    (v₁ : AugmentedRegularSpace R V₁ i) (v₂ : AugmentedRegularSpace R V₂ j) :
    P u₁ u₂ v₁ v₂ := by
  induction u₁ using Finsupp.induction_linear with
  | zero => exact h0 _ _ _ _ (Or.inl rfl)
  | add _ _ ha hb => exact hadd₁ _ _ _ _ _ ha hb
  | single x₁ r₁ =>
    induction u₂ using Finsupp.induction_linear with
    | zero => exact h0 _ _ _ _ (Or.inr (Or.inl rfl))
    | add _ _ ha hb => exact hadd₂ _ _ _ _ _ ha hb
    | single y₁ r₂ =>
      induction v₁ using Finsupp.induction_linear with
      | zero => exact h0 _ _ _ _ (Or.inr (Or.inr (Or.inl rfl)))
      | add _ _ ha hb => exact hadd₃ _ _ _ _ _ ha hb
      | single x₂ s₁ =>
        induction v₂ using Finsupp.induction_linear with
        | zero => exact h0 _ _ _ _ (Or.inr (Or.inr (Or.inr rfl)))
        | add _ _ ha hb => exact hadd₄ _ _ _ _ _ ha hb
        | single y₂ s₂ =>
          rw [show Finsupp.single x₁ r₁ = r₁ • augBasisElem R x₁ by simp [augBasisElem_def],
            show Finsupp.single y₁ r₂ = r₂ • augBasisElem R y₁ by simp [augBasisElem_def],
            show Finsupp.single x₂ s₁ = s₁ • augBasisElem R x₂ by simp [augBasisElem_def],
            show Finsupp.single y₂ s₂ = s₂ • augBasisElem R y₂ by simp [augBasisElem_def]]
          exact hsmul r₁ r₂ s₁ s₂ x₁ y₁ x₂ y₂

private theorem augStdPairing_ofNat_self {R V : Type*} [CommRing R] {r : ℕ} {i : ℤ}
    (h : (r : ℤ) = i) (γ : RegularPath V r) :
    augStdPairing R V i (augCast R V h (toAug R V r (regBasisElem R γ)))
      (augCast R V h (toAug R V r (regBasisElem R γ))) = 1 := by
  subst h
  rw [augCast_rfl, LinearEquiv.refl_apply, ← augBasisElem_ofNat]
  exact augStdPairing_augBasisElem_self (R := R) (i := (r : ℤ)) γ

private theorem augStdPairing_ofNat_of_ne {R V : Type*} [CommRing R] {r : ℕ} {i : ℤ}
    (h : (r : ℤ) = i) {γ₁ γ₂ : RegularPath V r} (hne : γ₁ ≠ γ₂) :
    augStdPairing R V i (augCast R V h (toAug R V r (regBasisElem R γ₁)))
      (augCast R V h (toAug R V r (regBasisElem R γ₂))) = 0 := by
  subst h
  rw [augCast_rfl, LinearEquiv.refl_apply, LinearEquiv.refl_apply,
    ← augBasisElem_ofNat, ← augBasisElem_ofNat]
  exact augStdPairing_augBasisElem_of_ne hne

/-- Multiplicativity of the standard pairing under `joinPath`. -/
theorem augStdPairing_joinPath_eq (R : Type*) [CommRing R] {X : Type u} {Y : Type v}
    (i j : ℤ) (u₁ v₁ : AugmentedRegularSpace R X i)
    (u₂ v₂ : AugmentedRegularSpace R Y j) :
    augStdPairing R (X ⊕ Y) (i + j + 1) (joinPath R i j u₁ u₂) (joinPath R i j v₁ v₂) =
      augStdPairing R X i u₁ v₁ * augStdPairing R Y j u₂ v₂ := by
  classical
  induction u₁, u₂, v₁, v₂ using aug_quad_prop with
  | h0 _ _ _ _ h =>
    rcases h with rfl | rfl | rfl | rfl <;> simp
  | hadd₁ _ _ _ _ _ ha hb => simp only [map_add, LinearMap.add_apply, add_mul]; rw [ha, hb]
  | hadd₂ _ _ _ _ _ ha hb => simp only [map_add, LinearMap.add_apply, mul_add]; rw [ha, hb]
  | hadd₃ _ _ _ _ _ ha hb =>
    simp only [map_add, LinearMap.add_apply, add_mul]; rw [ha, hb]
  | hadd₄ _ _ _ _ _ ha hb => simp only [map_add, mul_add]; rw [ha, hb]
  | hsmul r₁ r₂ s₁ s₂ x₁ y₁ x₂ y₂ =>
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    suffices h : augStdPairing R (X ⊕ Y) (i + j + 1)
          (joinPath R i j (augBasisElem R x₁) (augBasisElem R y₁))
          (joinPath R i j (augBasisElem R x₂) (augBasisElem R y₂)) =
        augStdPairing R X i (augBasisElem R x₁) (augBasisElem R x₂) *
          augStdPairing R Y j (augBasisElem R y₁) (augBasisElem R y₂) by
      rw [h]; ring
    cases i with
    | negSucc ki =>
      cases ki with
      | zero =>
        cases j with
        | negSucc kj =>
          cases kj with
          | zero =>
            let x₁' : AugPath X (-1) := x₁; let x₂' : AugPath X (-1) := x₂
            let y₁' : AugPath Y (-1) := y₁; let y₂' : AugPath Y (-1) := y₂
            change augStdPairing R (X ⊕ Y) (-1 + -1 + 1)
                (joinPath R (-1) (-1) (augBasisElem R x₁') (augBasisElem R y₁'))
                (joinPath R (-1) (-1) (augBasisElem R x₂') (augBasisElem R y₂')) =
              augStdPairing R X (-1) (augBasisElem R x₁') (augBasisElem R x₂') *
                augStdPairing R Y (-1) (augBasisElem R y₁') (augBasisElem R y₂')
            rw [augBasisElem_negOne R x₁', augBasisElem_negOne R y₁',
              augBasisElem_negOne R x₂', augBasisElem_negOne R y₂', joinPath_negOne_negOne,
              augEmptyElem_apply, augEmptyElem_apply, one_mul, one_smul,
              augEmptyElem_def (R := R) (V := X ⊕ Y), augEmptyElem_def (R := R) (V := X),
              augEmptyElem_def (R := R) (V := Y),
              augStdPairing_augBasisElem_self, augStdPairing_augBasisElem_self,
              augStdPairing_augBasisElem_self, mul_one]
          | succ kj' =>
            have : IsEmpty (AugPath Y (Int.negSucc (kj' + 1))) :=
              isEmpty_augPath_of_lt_negOne (by omega)
            exact isEmptyElim y₁
        | ofNat q =>
          let x₁' : AugPath X (-1) := x₁; let x₂' : AugPath X (-1) := x₂
          let y₁' : RegularPath Y q := y₁; let y₂' : RegularPath Y q := y₂
          change augStdPairing R (X ⊕ Y) (-1 + (q : ℤ) + 1)
              (joinPath R (-1) (q : ℤ) (augBasisElem R x₁')
                (augBasisElem R (i := (q : ℤ)) y₁'))
              (joinPath R (-1) (q : ℤ) (augBasisElem R x₂')
                (augBasisElem R (i := (q : ℤ)) y₂')) =
            augStdPairing R X (-1) (augBasisElem R x₁') (augBasisElem R x₂') *
              augStdPairing R Y (q : ℤ) (augBasisElem R (i := (q : ℤ)) y₁')
                (augBasisElem R (i := (q : ℤ)) y₂')
          rw [augBasisElem_negOne R x₁', augBasisElem_negOne R x₂', augEmptyElem_def,
            augStdPairing_augBasisElem_self, one_mul,
            joinPath_augBasisElem_negOne_ofNat, joinPath_augBasisElem_negOne_ofNat]
          have hq : (q : ℤ) = (-1 : ℤ) + (q : ℤ) + 1 := by omega
          change augStdPairing R (X ⊕ Y) (-1 + (q : ℤ) + 1)
              (augCast R (X ⊕ Y) hq (toAug R (X ⊕ Y) q (regBasisElem R y₁'.inr)))
              (augCast R (X ⊕ Y) hq (toAug R (X ⊕ Y) q (regBasisElem R y₂'.inr))) = _
          by_cases hy : y₁' = y₂'
          · subst hy
            rw [augStdPairing_ofNat_self hq _,
              augStdPairing_augBasisElem_self (R := R) (i := (q : ℤ)) y₁']
          · have hne : y₁'.inr (X := X) ≠ y₂'.inr := fun h ↦ hy (RegularPath.inr_injective h)
            rw [augStdPairing_ofNat_of_ne hq hne,
              augStdPairing_augBasisElem_of_ne (R := R) (i := (q : ℤ)) hy]
      | succ ki' =>
        have : IsEmpty (AugPath X (Int.negSucc (ki' + 1))) :=
          isEmpty_augPath_of_lt_negOne (by omega)
        exact isEmptyElim x₁
    | ofNat p =>
      cases j with
      | negSucc kj =>
        cases kj with
        | zero =>
          let x₁' : RegularPath X p := x₁; let x₂' : RegularPath X p := x₂
          let y₁' : AugPath Y (-1) := y₁; let y₂' : AugPath Y (-1) := y₂
          change augStdPairing R (X ⊕ Y) ((p : ℤ) + -1 + 1)
              (joinPath R (p : ℤ) (-1) (augBasisElem R (i := (p : ℤ)) x₁')
                (augBasisElem R y₁'))
              (joinPath R (p : ℤ) (-1) (augBasisElem R (i := (p : ℤ)) x₂')
                (augBasisElem R y₂')) =
            augStdPairing R X (p : ℤ) (augBasisElem R (i := (p : ℤ)) x₁')
                (augBasisElem R (i := (p : ℤ)) x₂') *
              augStdPairing R Y (-1) (augBasisElem R y₁') (augBasisElem R y₂')
          rw [augBasisElem_negOne R y₁', augBasisElem_negOne R y₂', augEmptyElem_def,
            augStdPairing_augBasisElem_self, mul_one,
            joinPath_augBasisElem_ofNat_negOne, joinPath_augBasisElem_ofNat_negOne]
          have hp : (p : ℤ) = (p : ℤ) + (-1 : ℤ) + 1 := by omega
          change augStdPairing R (X ⊕ Y) ((p : ℤ) + -1 + 1)
              (augCast R (X ⊕ Y) hp (toAug R (X ⊕ Y) p (regBasisElem R x₁'.inl)))
              (augCast R (X ⊕ Y) hp (toAug R (X ⊕ Y) p (regBasisElem R x₂'.inl))) = _
          by_cases hx : x₁' = x₂'
          · subst hx
            rw [augStdPairing_ofNat_self hp _,
              augStdPairing_augBasisElem_self (R := R) (i := (p : ℤ)) x₁']
          · have hne : x₁'.inl (Y := Y) ≠ x₂'.inl := fun h ↦ hx (RegularPath.inl_injective h)
            rw [augStdPairing_ofNat_of_ne hp hne,
              augStdPairing_augBasisElem_of_ne (R := R) (i := (p : ℤ)) hx]
        | succ kj' =>
          have : IsEmpty (AugPath Y (Int.negSucc (kj' + 1))) :=
            isEmpty_augPath_of_lt_negOne (by omega)
          exact isEmptyElim y₁
      | ofNat q =>
        let x₁' : RegularPath X p := x₁; let x₂' : RegularPath X p := x₂
        let y₁' : RegularPath Y q := y₁; let y₂' : RegularPath Y q := y₂
        change augStdPairing R (X ⊕ Y) ((p : ℤ) + (q : ℤ) + 1)
            (joinPath R (p : ℤ) (q : ℤ) (augBasisElem R (i := (p : ℤ)) x₁')
              (augBasisElem R (i := (q : ℤ)) y₁'))
            (joinPath R (p : ℤ) (q : ℤ) (augBasisElem R (i := (p : ℤ)) x₂')
              (augBasisElem R (i := (q : ℤ)) y₂')) =
          augStdPairing R X (p : ℤ) (augBasisElem R (i := (p : ℤ)) x₁')
            (augBasisElem R (i := (p : ℤ)) x₂') *
          augStdPairing R Y (q : ℤ) (augBasisElem R (i := (q : ℤ)) y₁')
            (augBasisElem R (i := (q : ℤ)) y₂')
        rw [joinPath_augBasisElem_ofNat_ofNat, joinPath_augBasisElem_ofNat_ofNat]
        have hpq : ((p + q + 1 : ℕ) : ℤ) = (p : ℤ) + (q : ℤ) + 1 := by omega
        change augStdPairing R (X ⊕ Y) ((p : ℤ) + (q : ℤ) + 1)
            (augCast R (X ⊕ Y) hpq (toAug R (X ⊕ Y) (p + q + 1) (regBasisElem R (x₁'.join y₁'))))
            (augCast R (X ⊕ Y) hpq
              (toAug R (X ⊕ Y) (p + q + 1) (regBasisElem R (x₂'.join y₂')))) = _
        by_cases hxy : x₁' = x₂' ∧ y₁' = y₂'
        · rcases hxy with ⟨hx, hy⟩
          subst hx hy
          rw [augStdPairing_ofNat_self hpq _,
            augStdPairing_augBasisElem_self (R := R) (i := (p : ℤ)) x₁',
            augStdPairing_augBasisElem_self (R := R) (i := (q : ℤ)) y₁', mul_one]
        · have hne : x₁'.join y₁' ≠ x₂'.join y₂' := fun he ↦ by
            have := RegularPath.join_injective (p := p) (q := q)
              (a₁ := (x₁', y₁')) (a₂ := (x₂', y₂')) he
            exact hxy ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
          rw [augStdPairing_ofNat_of_ne hpq hne]
          rcases not_and_or.mp hxy with hx | hy
          · rw [augStdPairing_augBasisElem_of_ne (R := R) (i := (p : ℤ)) hx, zero_mul]
          · rw [augStdPairing_augBasisElem_of_ne (R := R) (i := (q : ℤ)) hy, mul_zero]

private theorem fins_bilin_exists_single {R A B Γ : Type*} [CommRing R]
    (L : (A →₀ R) →ₗ[R] (B →₀ R) →ₗ[R] (Γ →₀ R))
    (u : A →₀ R) (v : B →₀ R) {γ : Γ} (h : L u v γ ≠ 0) :
    ∃ (a : A) (b : B), L (Finsupp.single a 1) (Finsupp.single b 1) γ ≠ 0 := by
  classical
  have hu : u = ∑ a ∈ u.support, u a • Finsupp.single a 1 := by
    conv_lhs => rw [← Finsupp.sum_single u]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hv : v = ∑ b ∈ v.support, v b • Finsupp.single b 1 := by
    conv_lhs => rw [← Finsupp.sum_single v]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hsum : L u v = ∑ a ∈ u.support, ∑ b ∈ v.support,
      (u a * v b) • L (Finsupp.single a 1) (Finsupp.single b 1) := by
    calc
      L u v = L (∑ a ∈ u.support, u a • Finsupp.single a 1) v := by rw [← hu]
      _ = ∑ a ∈ u.support, u a • L (Finsupp.single a 1) v := by
          simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
      _ = ∑ a ∈ u.support, u a • L (Finsupp.single a 1)
          (∑ b ∈ v.support, v b • Finsupp.single b 1) := by rw [← hv]
      _ = ∑ a ∈ u.support, ∑ b ∈ v.support,
          (u a * v b) • L (Finsupp.single a 1) (Finsupp.single b 1) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  have h1 : (∑ a ∈ u.support, ∑ b ∈ v.support,
      (u a * v b) • L (Finsupp.single a 1) (Finsupp.single b 1)) γ ≠ 0 := by
    rw [← hsum]; exact h
  rw [sum_apply] at h1
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
  rw [sum_apply] at ha
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  rw [smul_apply] at hb
  exact ⟨a, b, right_ne_zero_of_smul hb⟩

private theorem joinPath_apply_side_of_ne_zero (R : Type*) [CommRing R] {i j : ℤ} {r : ℕ}
    (h : i + j + 1 = (r : ℤ)) (u : AugmentedRegularSpace R X i) (v : AugmentedRegularSpace R Y j)
    (γ : RegularPath (X ⊕ Y) r)
    (hsupp : ((toAug R (X ⊕ Y) r).symm (augCast R (X ⊕ Y) h (joinPath R i j u v))) γ ≠ 0) :
    (∀ m : Fin (r + 1), (m : ℤ) ≤ i → (γ.val m).isLeft) ∧
      (∀ m : Fin (r + 1), i < (m : ℤ) → (γ.val m).isRight) := by
  classical
  let L : AugmentedRegularSpace R X i →ₗ[R] AugmentedRegularSpace R Y j →ₗ[R]
      RegularPathSpace R (X ⊕ Y) r :=
    (LinearMap.llcomp R (AugmentedRegularSpace R Y j)
      (AugmentedRegularSpace R (X ⊕ Y) (i + j + 1)) (RegularPathSpace R (X ⊕ Y) r)
      ((toAug R (X ⊕ Y) r).symm.toLinearMap.comp (augCast R (X ⊕ Y) h).toLinearMap)).comp
      (joinPath R i j)
  obtain ⟨a, b, hab⟩ := fins_bilin_exists_single L u v hsupp
  change ((toAug R (X ⊕ Y) r).symm (augCast R (X ⊕ Y) h
      (joinPath R i j (augBasisElem R a) (augBasisElem R b)))) γ ≠ 0 at hab
  cases i with
  | negSucc ki =>
    cases ki with
    | zero =>
      cases j with
      | negSucc kj => rw [Int.negSucc_eq] at h; exfalso; omega
      | ofNat q =>
        have hqr : q = r := by rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at h; omega
        subst hqr
        let b' : RegularPath Y q := b
        have h1 : (-1 : ℤ) + (q : ℤ) + 1 = (q : ℤ) := by omega
        change ((toAug R (X ⊕ Y) q).symm (augCast R (X ⊕ Y) h1 (joinPath R (-1) (q : ℤ)
            (augBasisElem R a) (augBasisElem R (i := (q : ℤ)) b')))) γ ≠ 0 at hab
        have hjb : joinPath R (-1) (q : ℤ) (augBasisElem R a)
              (augBasisElem R (i := (q : ℤ)) b') =
            augCast R (X ⊕ Y) (by omega : (q : ℤ) = (-1 : ℤ) + (q : ℤ) + 1)
              (toAug R (X ⊕ Y) q (regBasisElem R (b'.inr (X := X)))) :=
          joinPath_augBasisElem_negOne_ofNat R a b'
        have hjb' := congrArg (fun z ↦ (toAug R (X ⊕ Y) q).symm (augCast R (X ⊕ Y) h1 z) γ) hjb
        rw [hjb', augCast_cast] at hab
        have h2 : ((toAug R (X ⊕ Y) q).symm (augCast R (X ⊕ Y) (by rfl : (q : ℤ) = (q : ℤ))
            (toAug R (X ⊕ Y) q (regBasisElem R (b'.inr (X := X)))))) γ ≠ 0 := hab
        rw [augCast_rfl, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply] at h2
        by_cases hgb : γ = b'.inr
        · subst hgb
          refine ⟨fun m hm ↦ ?_, fun _ _ ↦ ?_⟩
          · rw [Int.negSucc_eq] at hm; exact absurd hm (by omega)
          · rw [RegularPath.inr_coe, ElementaryPath.inr_apply]; rfl
        · exact absurd (regBasisElem_of_ne (Ne.symm hgb)) h2
    | succ ki' =>
      have : IsEmpty (AugPath X (Int.negSucc (ki' + 1))) :=
        isEmpty_augPath_of_lt_negOne (by omega)
      exact isEmptyElim a
  | ofNat p =>
    cases j with
    | negSucc kj =>
      cases kj with
      | zero =>
        have hpr : p = r := by rw [Int.negSucc_eq, Int.ofNat_eq_natCast] at h; omega
        subst hpr
        let a' : RegularPath X p := a
        have h1 : (p : ℤ) + (-1 : ℤ) + 1 = (p : ℤ) := by omega
        change ((toAug R (X ⊕ Y) p).symm (augCast R (X ⊕ Y) h1 (joinPath R (p : ℤ) (-1)
            (augBasisElem R (i := (p : ℤ)) a') (augBasisElem R b)))) γ ≠ 0 at hab
        have hja : joinPath R (p : ℤ) (-1) (augBasisElem R (i := (p : ℤ)) a')
              (augBasisElem R b) =
            augCast R (X ⊕ Y) (by omega : (p : ℤ) = (p : ℤ) + (-1 : ℤ) + 1)
              (toAug R (X ⊕ Y) p (regBasisElem R (a'.inl (Y := Y)))) :=
          joinPath_augBasisElem_ofNat_negOne R a' b
        have hja' := congrArg (fun z ↦ (toAug R (X ⊕ Y) p).symm (augCast R (X ⊕ Y) h1 z) γ) hja
        rw [hja', augCast_cast] at hab
        have h2 : ((toAug R (X ⊕ Y) p).symm (augCast R (X ⊕ Y) (by rfl : (p : ℤ) = (p : ℤ))
            (toAug R (X ⊕ Y) p (regBasisElem R (a'.inl (Y := Y)))))) γ ≠ 0 := hab
        rw [augCast_rfl, LinearEquiv.refl_apply, LinearEquiv.symm_apply_apply] at h2
        by_cases hga : γ = a'.inl
        · subst hga
          refine ⟨fun _ _ ↦ ?_, fun m hm ↦ ?_⟩
          · rw [RegularPath.inl_coe, ElementaryPath.inl_apply]; rfl
          · rw [Int.ofNat_eq_natCast] at hm
            have := m.isLt
            exfalso; omega
        · exact absurd (regBasisElem_of_ne (Ne.symm hga)) h2
      | succ kj' =>
        have : IsEmpty (AugPath Y (Int.negSucc (kj' + 1))) :=
          isEmpty_augPath_of_lt_negOne (by omega)
        exact isEmptyElim b
    | ofNat q =>
      have hpr : p + q + 1 = r := by rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast] at h; omega
      let x : RegularPath X p := a
      let y : RegularPath Y q := b
      have hab' : ((toAug R (X ⊕ Y) r).symm (augCast R (X ⊕ Y) h
          (joinPath R (p : ℤ) (q : ℤ) (augBasisElem R (i := (p : ℤ)) x)
            (augBasisElem R (i := (q : ℤ)) y)))) γ ≠ 0 := hab
      rw [joinPath_augBasisElem_ofNat_ofNat] at hab'
      let xy : RegularPath (X ⊕ Y) r :=
        ⟨(x.join y).val ∘ Fin.cast (by rw [hpr]), ElementaryPath.isRegular_iff.mpr fun k ↦
          (ElementaryPath.isRegular_iff.mp (x.join y).property) ⟨k.val, by omega⟩⟩
      have hcast :
          augCast R (X ⊕ Y) h (toAug R (X ⊕ Y) (p + q + 1) (regBasisElem R (x.join y))) =
            toAug R (X ⊕ Y) r (regBasisElem R xy) :=
        augCast_regBasisElem_of_ext h (x.join y) xy fun _ ↦ rfl
      change ((toAug R (X ⊕ Y) r).symm (augCast R (X ⊕ Y) h
          (toAug R (X ⊕ Y) (p + q + 1) (regBasisElem R (x.join y))))) γ ≠ 0 at hab'
      rw [hcast, LinearEquiv.symm_apply_apply] at hab'
      by_cases hxy : γ = xy
      · subst hxy
        refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
        · rw [Int.ofNat_eq_natCast] at hm
          have hm' : (⟨m.val, by omega⟩ : Fin (p + q + 1 + 1)) =
              ⟨(⟨m.val, by omega⟩ : Fin (p + 1)).val, by omega⟩ := rfl
          change ((x.join y).val ⟨m.val, by omega⟩).isLeft = true
          rw [hm', RegularPath.join_coe, ElementaryPath.join_inl_part]; rfl
        · rw [Int.ofNat_eq_natCast] at hm
          have hm' : (⟨m.val, by omega⟩ : Fin (p + q + 1 + 1)) =
              ⟨p + 1 + (⟨m.val - (p + 1), by omega⟩ : Fin (q + 1)).val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          change ((x.join y).val ⟨m.val, by omega⟩).isRight = true
          rw [hm', RegularPath.join_coe, ElementaryPath.join_inr_part]; rfl
      · exact absurd (regBasisElem_of_ne (Ne.symm hxy)) hab'

/-- Orthogonality of `joinPath` summands of distinct bidegrees under `augStdPairing`. -/
theorem augStdPairing_joinPath_of_ne (R : Type*) [CommRing R] {X : Type u} {Y : Type v}
    {i₁ j₁ i₂ j₂ : ℤ} (h : i₁ + j₁ + 1 = i₂ + j₂ + 1) (hi : i₁ ≠ i₂)
    (u₁ : AugmentedRegularSpace R X i₁) (u₂ : AugmentedRegularSpace R Y j₁)
    (v₁ : AugmentedRegularSpace R X i₂) (v₂ : AugmentedRegularSpace R Y j₂) :
    augStdPairing R (X ⊕ Y) (i₂ + j₂ + 1)
      (augCast R (X ⊕ Y) h (joinPath R i₁ j₁ u₁ u₂)) (joinPath R i₂ j₂ v₁ v₂) = 0 := by
  classical
  by_cases hi1 : i₁ < -1
  · simp [joinPath_lt_negOne_left R hi1]
  · by_cases hj1 : j₁ < -1
    · simp [joinPath_lt_negOne_right R hj1]
    · by_cases hi2 : i₂ < -1
      · simp [joinPath_lt_negOne_left R hi2]
      · by_cases hj2 : j₂ < -1
        · simp [joinPath_lt_negOne_right R hj2]
        · have hge : 0 ≤ i₂ + j₂ + 1 := by
            by_contra hlt
            have : i₁ = -1 := by omega
            have : i₂ = -1 := by omega
            exact hi (by omega)
          obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le hge
          have h1 : i₁ + j₁ + 1 = (r : ℤ) := h.trans hr
          have h2 : i₂ + j₂ + 1 = (r : ℤ) := hr
          rw [← augStdPairing_augCast (h := h2), augCast_cast, augStdPairing_apply]
          refine Finset.sum_eq_zero fun γ hγ ↦ ?_
          have hnz1 : ((toAug R (X ⊕ Y) r).symm
              (augCast R (X ⊕ Y) h1 (joinPath R i₁ j₁ u₁ u₂))) γ ≠ 0 :=
            Finsupp.mem_support_iff.mp hγ
          by_cases hnz2 : ((toAug R (X ⊕ Y) r).symm
              (augCast R (X ⊕ Y) h2 (joinPath R i₂ j₂ v₁ v₂))) γ = 0
          · change _ * ((toAug R (X ⊕ Y) r).symm
              (augCast R (X ⊕ Y) h2 (joinPath R i₂ j₂ v₁ v₂))) γ = 0
            rw [hnz2, mul_zero]
          · exfalso
            have hs1 := joinPath_apply_side_of_ne_zero R h1 u₁ u₂ γ hnz1
            have hs2 := joinPath_apply_side_of_ne_zero R h2 v₁ v₂ γ hnz2
            rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
            · let m : Fin (r + 1) := ⟨(i₁ + 1).toNat, by omega⟩
              exact absurd (hs2.1 m (by simp only [m]; omega))
                (Sum.not_isLeft.mpr (hs1.2 m (by simp only [m]; omega)))
            · exact hi rfl
            · let m : Fin (r + 1) := ⟨(i₂ + 1).toNat, by omega⟩
              exact absurd (hs1.1 m (by simp only [m]; omega))
                (Sum.not_isLeft.mpr (hs2.2 m (by simp only [m]; omega)))

end AugmentedJoinProduct
end PathHomology
