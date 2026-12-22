module

public import PaperLib.Geometry.Building.ZeroHecke
public import PaperLib.GroupTheory.Coxeter.CosetInterval
public import TauCeti.GroupTheory.Coxeter.ChainProperty
public import TauCeti.GroupTheory.Coxeter.Restriction

/-!
# The $J$-Twisted Bruhat Order on a Coxeter Group

Let `cs : CoxeterSystem M W` be an arbitrary (possibly infinite) Coxeter system on a group `W`
with simple reflections indexed by `B`, and let `J : Set B` be a subset of simple indices. Every
`w : W` factors uniquely along `W_J = cs.parabolic J` as `w = w_J * ʲw`, where
`w_J = cs.leftParabolicPart J w ∈ W_J` and `ʲw = cs.minimalRightCosetRep J w` has no left descent
in `J`, with additive lengths `ℓ(w) = ℓ(w_J) + ℓ(ʲw)`.

Following Dyer and Bao–He, we develop the **$J$-twisted length**
`cs.twistedLength J w = (ℓ(ʲw) : ℤ) - (ℓ(w_J) : ℤ)` and the **$J$-twisted Bruhat order**
`cs.TwistedBruhatLE J v w` (`v ≤_J w`), defined by `∃ u ∈ W_J, w_J ≤ v_J * u⁻¹ ∧ u * ʲv ≤ ʲw`.

## Main declarations

* `CoxeterSystem.minimalRightCosetRep`, `CoxeterSystem.leftParabolicPart`,
  `CoxeterSystem.parabolicSystem_bruhatLE_iff`: left parabolic factorization `w = w_J * ʲw`,
  nested compatibility for `I ⊆ K`, right-coset Deodhar lemma, and parabolic Bruhat restriction.
* `CoxeterSystem.bruhatLE_demazureMul_iff`,
  `CoxeterSystem.exists_bruhatLE_demazureMul_of_bruhatLE_mul`: Bruhat product characterization of
  $0$-Hecke multiplication and right-multiplication Demazure transfer.
* `CoxeterSystem.twistedLength`, `CoxeterSystem.TwistedBruhatLE`, `CoxeterSystem.TwistedBruhatLT`,
  `CoxeterSystem.twistedBruhatPartialOrder`,
  `CoxeterSystem.twistedBruhatOrderIsoOfFiniteParabolic`: partial order axioms, strict length
  monotonicity, boundary cases (`J = ∅`, `J = Set.univ`), coset characterizations, and the
  finite-parabolic order isomorphism `w ↦ w₀^J * w`.
* `CoxeterSystem.twistedBruhatInterval`, `CoxeterSystem.finite_twistedBruhatInterval`,
  `CoxeterSystem.IsTwistedRightDescent`, `CoxeterSystem.TwistedBruhatCovBy`,
  `CoxeterSystem.TwistedBruhatChain`, `CoxeterSystem.exists_twistedBruhatChain`: unconditional
  local finiteness, left/right lifting properties, Dyer's chain property, and gradedness.
* `CoxeterSystem.TwistedBruhatPoset`, `CoxeterSystem.TwistedBruhatIntervalPoset`: bundled locally
  finite posets `(W, ≤_J)` and `ʲQ = {(v, w) | v ≤_J w}` with graded covers on `ʲQ` and
  `WithBot (ʲQ)`, plus concrete `[Nontrivial]` witnesses on `Equiv.Perm (Fin 3)`.

## References

* Huanchen Bao, Xuhua He, *Product structure and regularity theorem for totally nonnegative flag
  varieties*, arXiv:2203.02137 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### Left parabolic factorization and Demazure–Bruhat transfer -/

section LeftParabolicDecomp

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **minimal right-coset representative** `ʲw` of the right coset `W_J · w`: the unique
element of `W_J · w` with no left descent in `J`, defined as `(cs.minimalCosetRep J w⁻¹)⁻¹`. -/
noncomputable def minimalRightCosetRep (J : Set B) (w : W) : W := (cs.minimalCosetRep J w⁻¹)⁻¹
theorem minimalRightCosetRep_def (J : Set B) (w : W) :
    cs.minimalRightCosetRep J w = (cs.minimalCosetRep J w⁻¹)⁻¹ := (rfl)

/-- The **left parabolic part** `w_J` of `w` along `cs.parabolic J`: the unique factor in
`cs.parabolic J` satisfying `w = w_J * ʲw`. -/
noncomputable def leftParabolicPart (J : Set B) (w : W) : W := w * cs.minimalCosetRep J w⁻¹
theorem leftParabolicPart_def (J : Set B) (w : W) :
    cs.leftParabolicPart J w = w * cs.minimalCosetRep J w⁻¹ := (rfl)

/-- The minimal right-coset representative `ʲw` has no left descent in `J`. -/
theorem not_isLeftDescent_minimalRightCosetRep (J : Set B) (w : W) :
    ∀ i ∈ J, ¬ cs.IsLeftDescent (cs.minimalRightCosetRep J w) i := fun i hi ↦ by
  rw [minimalRightCosetRep, cs.isLeftDescent_inv_iff]
  exact cs.isMinimalCosetRep_iff.mp (cs.isMinimalCosetRep_minimalCosetRep J w⁻¹) i hi

/-- The left parabolic part `w_J` lies in `cs.parabolic J`. -/
theorem leftParabolicPart_mem (J : Set B) (w : W) :
    cs.leftParabolicPart J w ∈ cs.parabolic J := by
  simpa [leftParabolicPart] using cs.inv_mul_minimalCosetRep_mem J w⁻¹

@[simp, grind =] theorem leftParabolicPart_mul_minimalRightCosetRep (J : Set B) (w : W) :
    cs.leftParabolicPart J w * cs.minimalRightCosetRep J w = w := by
  rw [leftParabolicPart, minimalRightCosetRep, mul_inv_cancel_right]

/-- Lengths add across the canonical left parabolic factorization `w = w_J * ʲw`. -/
theorem length_leftParabolicPart_add_length_minimalRightCosetRep (J : Set B) (w : W) :
    cs.length (cs.leftParabolicPart J w) + cs.length (cs.minimalRightCosetRep J w) =
      cs.length w := by
  have h := cs.length_mul_of_forall_not_isLeftDescent (cs.leftParabolicPart_mem J w)
    (cs.not_isLeftDescent_minimalRightCosetRep J w)
  rwa [cs.leftParabolicPart_mul_minimalRightCosetRep, eq_comm] at h

private lemma leftParabolicPart_minimalRightCosetRep_mul_eq {J : Set B} {x y : W}
    (hx : x ∈ cs.parabolic J) (hy : ∀ i ∈ J, ¬ cs.IsLeftDescent y i) :
    cs.leftParabolicPart J (x * y) = x ∧ cs.minimalRightCosetRep J (x * y) = y := by
  obtain ⟨_, -, huniq⟩ := cs.existsUnique_mem_parabolic_mul J (x * y)
  have h₁ := huniq (cs.leftParabolicPart J (x * y), cs.minimalRightCosetRep J (x * y))
    ⟨cs.leftParabolicPart_mem J _, cs.not_isLeftDescent_minimalRightCosetRep J _,
      (cs.leftParabolicPart_mul_minimalRightCosetRep J _).symm⟩
  exact Prod.mk.inj (h₁.trans (huniq (x, y) ⟨hx, hy, rfl⟩).symm)

theorem leftParabolicPart_mul_of_not_isLeftDescent {J : Set B} {x y : W}
    (hx : x ∈ cs.parabolic J) (hy : ∀ i ∈ J, ¬ cs.IsLeftDescent y i) :
    cs.leftParabolicPart J (x * y) = x := (leftParabolicPart_minimalRightCosetRep_mul_eq cs hx hy).1
theorem minimalRightCosetRep_mul_of_not_isLeftDescent {J : Set B} {x y : W}
    (hx : x ∈ cs.parabolic J) (hy : ∀ i ∈ J, ¬ cs.IsLeftDescent y i) :
    cs.minimalRightCosetRep J (x * y) = y :=
  (leftParabolicPart_minimalRightCosetRep_mul_eq cs hx hy).2
theorem leftParabolicPart_eq_self_of_mem {J : Set B} {w : W} (hw : w ∈ cs.parabolic J) :
    cs.leftParabolicPart J w = w := by
  simpa using
    cs.leftParabolicPart_mul_of_not_isLeftDescent hw (fun i _ ↦ cs.not_isLeftDescent_one i)
theorem minimalRightCosetRep_eq_one_of_mem {J : Set B} {w : W} (hw : w ∈ cs.parabolic J) :
    cs.minimalRightCosetRep J w = 1 := by
  simpa using
    cs.minimalRightCosetRep_mul_of_not_isLeftDescent hw (fun i _ ↦ cs.not_isLeftDescent_one i)
theorem minimalRightCosetRep_eq_self_of_not_isLeftDescent {J : Set B} {w : W}
    (hw : ∀ i ∈ J, ¬ cs.IsLeftDescent w i) : cs.minimalRightCosetRep J w = w := by
  simpa using cs.minimalRightCosetRep_mul_of_not_isLeftDescent (one_mem (cs.parabolic J)) hw
theorem leftParabolicPart_eq_one_of_not_isLeftDescent {J : Set B} {w : W}
    (hw : ∀ i ∈ J, ¬ cs.IsLeftDescent w i) : cs.leftParabolicPart J w = 1 := by
  simpa using cs.leftParabolicPart_mul_of_not_isLeftDescent (one_mem (cs.parabolic J)) hw

@[simp] theorem leftParabolicPart_one (J : Set B) : cs.leftParabolicPart J 1 = 1 :=
  cs.leftParabolicPart_eq_self_of_mem (one_mem _)
@[simp] theorem minimalRightCosetRep_one (J : Set B) : cs.minimalRightCosetRep J 1 = 1 :=
  cs.minimalRightCosetRep_eq_one_of_mem (one_mem _)
@[simp] theorem leftParabolicPart_idem (J : Set B) (w : W) :
    cs.leftParabolicPart J (cs.leftParabolicPart J w) = cs.leftParabolicPart J w :=
  cs.leftParabolicPart_eq_self_of_mem (cs.leftParabolicPart_mem J w)
@[simp] theorem minimalRightCosetRep_idem (J : Set B) (w : W) :
    cs.minimalRightCosetRep J (cs.minimalRightCosetRep J w) = cs.minimalRightCosetRep J w :=
  cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent
    (cs.not_isLeftDescent_minimalRightCosetRep J w)
@[simp] theorem leftParabolicPart_empty (w : W) : cs.leftParabolicPart ∅ w = 1 :=
  cs.leftParabolicPart_eq_one_of_not_isLeftDescent (by simp)
@[simp] theorem minimalRightCosetRep_empty (w : W) : cs.minimalRightCosetRep ∅ w = w :=
  cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent (by simp)
@[simp] theorem leftParabolicPart_univ (w : W) : cs.leftParabolicPart Set.univ w = w :=
  cs.leftParabolicPart_eq_self_of_mem (cs.parabolic_univ ▸ Subgroup.mem_top w)
@[simp] theorem minimalRightCosetRep_univ (w : W) : cs.minimalRightCosetRep Set.univ w = 1 :=
  cs.minimalRightCosetRep_eq_one_of_mem (cs.parabolic_univ ▸ Subgroup.mem_top w)

theorem minimalRightCosetRep_mul_left_of_mem {J : Set B} {p w : W} (hp : p ∈ cs.parabolic J) :
    cs.minimalRightCosetRep J (p * w) = cs.minimalRightCosetRep J w := by
  conv_lhs => rw [← cs.leftParabolicPart_mul_minimalRightCosetRep J w, ← mul_assoc]
  exact cs.minimalRightCosetRep_mul_of_not_isLeftDescent (mul_mem hp (cs.leftParabolicPart_mem J w))
    (cs.not_isLeftDescent_minimalRightCosetRep J w)
theorem leftParabolicPart_mul_left_of_mem {J : Set B} {p w : W} (hp : p ∈ cs.parabolic J) :
    cs.leftParabolicPart J (p * w) = p * cs.leftParabolicPart J w := by
  conv_lhs => rw [← cs.leftParabolicPart_mul_minimalRightCosetRep J w, ← mul_assoc]
  exact cs.leftParabolicPart_mul_of_not_isLeftDescent (mul_mem hp (cs.leftParabolicPart_mem J w))
    (cs.not_isLeftDescent_minimalRightCosetRep J w)

private lemma isMinimalCosetRep_inv_of_not_isLeftDescent {J : Set B} {y : W}
    (hy : ∀ i ∈ J, ¬ cs.IsLeftDescent y i) : cs.IsMinimalCosetRep J y⁻¹ :=
  cs.isMinimalCosetRep_iff.mpr fun i hi hd ↦ hy i hi (cs.isRightDescent_inv_iff.mp hd)

/-- An element `y ∈ ʲW` lies below `p * y` for every `p ∈ W_J`. -/
theorem bruhatLE_mul_of_not_isLeftDescent {J : Set B} {p y : W}
    (hp : p ∈ cs.parabolic J) (hy : ∀ i ∈ J, ¬ cs.IsLeftDescent y i) :
    cs.BruhatLE y (p * y) := by
  simpa only [mul_inv_rev, inv_inv] using
    ((isMinimalCosetRep_inv_of_not_isLeftDescent cs hy).bruhatLE_mul cs (inv_mem hp)).inv

/-- An element `p ∈ W_J` lies below `p * y` for every `y ∈ ʲW`. -/
theorem bruhatLE_mul_right_of_not_isLeftDescent {J : Set B} {p y : W}
    (hp : p ∈ cs.parabolic J) (hy : ∀ i ∈ J, ¬ cs.IsLeftDescent y i) :
    cs.BruhatLE p (p * y) := by
  have hlen := cs.length_mul_of_forall_not_isLeftDescent hp hy
  obtain ⟨α, hα, rfl⟩ := cs.exists_isReduced p; obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced y
  rw [← cs.wordProd_append] at hlen ⊢
  exact cs.bruhatLE_wordProd_of_sublist
    (by rw [IsReduced, hlen, hα.eq, hω.eq, List.length_append]) (List.sublist_append_left α ω)

theorem minimalRightCosetRep_bruhatLE (J : Set B) (w : W) :
    cs.BruhatLE (cs.minimalRightCosetRep J w) w := by
  simpa only [minimalRightCosetRep, inv_inv] using (cs.minimalCosetRep_bruhatLE J w⁻¹).inv
variable {cs} in
theorem BruhatLE.minimalRightCosetRep (J : Set B) {v w : W} (h : cs.BruhatLE v w) :
    cs.BruhatLE (cs.minimalRightCosetRep J v) (cs.minimalRightCosetRep J w) :=
  (h.inv.minimalCosetRep J).inv

/-- For `I ⊆ K`, the nested left parabolic part satisfies `(w_K)_I = w_I`. -/
theorem leftParabolicPart_leftParabolicPart_of_subset {I K : Set B} (hIK : I ⊆ K) (w : W) :
    cs.leftParabolicPart I (cs.leftParabolicPart K w) = cs.leftParabolicPart I w := by
  have hmin : ∀ i ∈ I, ¬ cs.IsLeftDescent
      (cs.minimalRightCosetRep I (cs.leftParabolicPart K w) * cs.minimalRightCosetRep K w) i := by
    intro i hi hdesc
    have heq := (inv_mul_eq_of_eq_mul
      (cs.leftParabolicPart_mul_minimalRightCosetRep I (cs.leftParabolicPart K w)).symm).symm
    have hmid : (cs.minimalRightCosetRep I (cs.leftParabolicPart K w))⁻¹ ∈ cs.parabolic K :=
      inv_mem (heq ▸ mul_mem (inv_mem (cs.parabolic_mono hIK (cs.leftParabolicPart_mem I _)))
        (cs.leftParabolicPart_mem K w))
    have hinv := isMinimalCosetRep_inv_of_not_isLeftDescent cs
      (cs.not_isLeftDescent_minimalRightCosetRep K w)
    exact cs.not_isRightDescent_mul_of_isMinimalCosetRep hinv hmid
      (cs.simple_mem_parabolic (hIK hi))
      (by rw [cs.isRightDescent_inv_iff]; exact cs.not_isLeftDescent_minimalRightCosetRep I _ i hi)
      (by simpa [mul_inv_rev] using cs.isRightDescent_inv_iff.mpr hdesc)
  have hprod : cs.leftParabolicPart I (cs.leftParabolicPart K w) *
      (cs.minimalRightCosetRep I (cs.leftParabolicPart K w) * cs.minimalRightCosetRep K w) = w := by
    rw [← mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep,
      cs.leftParabolicPart_mul_minimalRightCosetRep]
  exact (hprod ▸ cs.leftParabolicPart_mul_of_not_isLeftDescent
    (cs.leftParabolicPart_mem I _) hmin).symm

/-- For `I ⊆ K`, the nested minimal right-coset representative factors as
`ⁱw = ⁱ(w_K) * ᵏw`. -/
theorem minimalRightCosetRep_eq_mul_of_subset {I K : Set B} (hIK : I ⊆ K) (w : W) :
    cs.minimalRightCosetRep I w =
      cs.minimalRightCosetRep I (cs.leftParabolicPart K w) * cs.minimalRightCosetRep K w := by
  apply mul_left_cancel (a := cs.leftParabolicPart I w)
  rw [cs.leftParabolicPart_mul_minimalRightCosetRep, ← mul_assoc,
    ← cs.leftParabolicPart_leftParabolicPart_of_subset hIK w,
    cs.leftParabolicPart_mul_minimalRightCosetRep, cs.leftParabolicPart_mul_minimalRightCosetRep]

/-- **Right-coset Deodhar lemma**: for `y ∈ ʲW` and `i : B`, either `y * sᵢ ∈ ʲW` or
`y * sᵢ = sⱼ * y` for some `j ∈ J`. -/
theorem mul_simple_not_isLeftDescent_or_exists_eq_simple_mul {J : Set B} {y : W}
    (hy : ∀ j ∈ J, ¬ cs.IsLeftDescent y j) (i : B) :
    (∀ j ∈ J, ¬ cs.IsLeftDescent (y * cs.simple i) j) ∨
      ∃ j ∈ J, y * cs.simple i = cs.simple j * y := by
  rcases (isMinimalCosetRep_inv_of_not_isLeftDescent cs hy).simple_mul_or_exists_eq_mul_simple
      cs i with hmin | ⟨j, hj, heq⟩
  · exact Or.inl fun j hj hd ↦ cs.isMinimalCosetRep_iff.mp hmin j hj
      (by simpa [mul_inv_rev, cs.inv_simple] using cs.isRightDescent_inv_iff.mpr hd)
  · exact Or.inr ⟨j, hj, by simpa [mul_inv_rev, cs.inv_simple] using congrArg Inv.inv heq⟩

/-- Removing a right descent keeps an element in `ʲW`. -/
theorem not_isLeftDescent_mul_simple_of_isRightDescent {J : Set B} {y : W}
    (hy : ∀ j ∈ J, ¬ cs.IsLeftDescent y j) {i : B} (hi : cs.IsRightDescent y i) :
    ∀ j ∈ J, ¬ cs.IsLeftDescent (y * cs.simple i) j := by
  have hmin := (isMinimalCosetRep_inv_of_not_isLeftDescent cs hy).simple_mul_of_isLeftDescent cs
    (cs.isLeftDescent_inv_iff.mpr hi)
  exact fun j hj hd ↦ cs.isMinimalCosetRep_iff.mp hmin j hj
    (by simpa [mul_inv_rev, cs.inv_simple] using cs.isRightDescent_inv_iff.mpr hd)

/-- Bruhat order on `cs.parabolicSystem J` coincides with the restriction of the ambient Bruhat
order. -/
theorem parabolicSystem_bruhatLE_iff {J : Set B} {u v : cs.parabolic J} :
    (cs.parabolicSystem J).BruhatLE u v ↔ cs.BruhatLE u.val v.val := by
  obtain ⟨ω, hω, hωv⟩ := (cs.parabolicSystem J).exists_isReduced v
  have hω_amb : cs.IsReduced (ω.map Subtype.val) := (cs.parabolicSystem_isReduced_iff J ω).mp hω
  have hv_amb : cs.wordProd (ω.map Subtype.val) = v.val := by
    rw [← cs.parabolicSystem_wordProd J ω, ← hωv]
  rw [hωv, (cs.parabolicSystem J).bruhatLE_iff_exists_sublist_wordProd_eq hω,
    ← hωv, ← hv_amb, cs.bruhatLE_iff_exists_sublist_wordProd_eq hω_amb]
  refine ⟨fun ⟨σ, hσω, hσu⟩ ↦ ⟨σ.map Subtype.val, hσω.map Subtype.val, by
      rw [← cs.parabolicSystem_wordProd J σ, hσu]⟩, fun ⟨τ, hτω, hτu⟩ ↦ ?_⟩
  obtain ⟨σ, hσω, rfl⟩ := List.sublist_map_iff.mp hτω
  exact ⟨σ, hσω, Subtype.ext (by rw [cs.parabolicSystem_wordProd J σ, hτu])⟩

end LeftParabolicDecomp

section DemazureTransfer

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- **Bruhat product characterization of Demazure multiplication**: `w ≤ p ⋆ q` in Bruhat order
if and only if `w = p' * q'` for some `p' ≤ p` and `q' ≤ q`. -/
theorem bruhatLE_demazureMul_iff {p q w : W} :
    cs.BruhatLE w (cs.demazureMul p q) ↔
      ∃ p' q' : W, cs.BruhatLE p' p ∧ cs.BruhatLE q' q ∧ w = p' * q' := by
  obtain ⟨ωp, hωp, rfl⟩ := cs.exists_isReduced p; obtain ⟨ωq, hωq, rfl⟩ := cs.exists_isReduced q
  conv_lhs =>
    rw [← cs.demazureProd_eq_wordProd_of_isReduced hωp,
      ← cs.demazureProd_eq_wordProd_of_isReduced hωq,
      ← cs.demazureProd_append, cs.bruhatLE_demazureProd_iff_exists_sublist_wordProd_eq]
  refine ⟨fun ⟨σ, hσ, h⟩ ↦ ?_, fun ⟨p', q', hp', hq', h⟩ ↦ ?_⟩
  · subst h; obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.sublist_append_iff.mp hσ
    exact ⟨cs.wordProd σ₁, cs.wordProd σ₂, cs.bruhatLE_wordProd_of_sublist hωp hσ₁,
      cs.bruhatLE_wordProd_of_sublist hωq hσ₂, cs.wordProd_append σ₁ σ₂⟩
  · subst h; obtain ⟨σ₁, hσ₁, rfl⟩ := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hωp).mp hp'
    obtain ⟨σ₂, hσ₂, rfl⟩ := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hωq).mp hq'
    exact ⟨σ₁ ++ σ₂, hσ₁.append hσ₂, cs.wordProd_append σ₁ σ₂⟩

private lemma bruhatLE_mul_demazureMul (p q : W) : cs.BruhatLE (p * q) (cs.demazureMul p q) :=
  cs.bruhatLE_demazureMul_iff.mpr ⟨p, q, cs.bruhatLE_refl p, cs.bruhatLE_refl q, rfl⟩
private lemma demazureMul_mono_aux {p₁ p₂ q₁ q₂ : W}
    (hp : cs.BruhatLE p₁ p₂) (hq : cs.BruhatLE q₁ q₂) :
    cs.BruhatLE (cs.demazureMul p₁ q₁) (cs.demazureMul p₂ q₂) := by
  obtain ⟨p', q', hp', hq', heq⟩ := cs.bruhatLE_demazureMul_iff.mp (cs.bruhatLE_refl _)
  exact cs.bruhatLE_demazureMul_iff.mpr ⟨p', q', hp'.trans hp, hq'.trans hq, heq⟩
private lemma demazureMul_eq_mul_of_length_add_aux {p q : W}
    (h : cs.length (p * q) = cs.length p + cs.length q) : cs.demazureMul p q = p * q := by
  obtain ⟨ωp, hωp, rfl⟩ := cs.exists_isReduced p; obtain ⟨ωq, hωq, rfl⟩ := cs.exists_isReduced q
  have hcat : cs.IsReduced (ωp ++ ωq) := by
    rw [IsReduced, cs.wordProd_append, h, hωp.eq, hωq.eq, List.length_append]
  conv_lhs =>
    rw [← cs.demazureProd_eq_wordProd_of_isReduced hωp,
      ← cs.demazureProd_eq_wordProd_of_isReduced hωq,
      ← cs.demazureProd_append, cs.demazureProd_eq_wordProd_of_isReduced hcat, cs.wordProd_append]
private lemma demazureMul_mem_parabolic_aux {J : Set B} {p q : W}
    (hp : p ∈ cs.parabolic J) (hq : q ∈ cs.parabolic J) :
    cs.demazureMul p q ∈ cs.parabolic J := by
  obtain ⟨p', q', hp', hq', heq⟩ := cs.bruhatLE_demazureMul_iff.mp (cs.bruhatLE_refl _)
  exact heq ▸ mul_mem (cs.mem_parabolic_of_bruhatLE hp hp') (cs.mem_parabolic_of_bruhatLE hq hq')
private lemma exists_mul_eq_of_bruhatLE_mul {p q w : W} (h : cs.BruhatLE w (p * q)) :
    ∃ p' q' : W, cs.BruhatLE p' p ∧ cs.BruhatLE q' q ∧ w = p' * q' :=
  cs.bruhatLE_demazureMul_iff.mp (h.trans (bruhatLE_mul_demazureMul cs p q))
private lemma mul_minimalRightCosetRep_mono {J : Set B} {u₁ u₂ y : W}
    (hu₁ : u₁ ∈ cs.parabolic J) (hu₂ : u₂ ∈ cs.parabolic J)
    (hy : ∀ i ∈ J, ¬ cs.IsLeftDescent y i) (hle : cs.BruhatLE u₁ u₂) :
    cs.BruhatLE (u₁ * y) (u₂ * y) := by
  rw [← demazureMul_eq_mul_of_length_add_aux cs (cs.length_mul_of_forall_not_isLeftDescent hu₁ hy),
    ← demazureMul_eq_mul_of_length_add_aux cs (cs.length_mul_of_forall_not_isLeftDescent hu₂ hy)]
  exact demazureMul_mono_aux cs hle (cs.bruhatLE_refl y)
private lemma bruhatLE_mul_simple_of_not_bruhatLE {c v : W} {i : B}
    (h : cs.BruhatLE c (v * cs.simple i)) (hnot : ¬ cs.BruhatLE c v) :
    cs.BruhatLE (c * cs.simple i) v := by
  have hv : ¬ cs.IsRightDescent v i := fun hd ↦
    hnot (h.trans (cs.bruhatStep_mul_simple_of_isRightDescent i hd).bruhatLE)
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced v
  have hωi : cs.IsReduced (ω ++ [i]) := by
    rw [IsReduced, cs.wordProd_append, cs.wordProd_singleton, List.length_append,
      List.length_singleton, cs.not_isRightDescent_iff.mp hv, hω.eq]
  rw [← cs.wordProd_singleton i, ← cs.wordProd_append] at h
  obtain ⟨σ, hσ, hσc⟩ := (cs.bruhatLE_iff_exists_sublist_wordProd_eq hωi).mp h
  obtain ⟨σ₁, σ₂, rfl, hσ₁, hσ₂⟩ := List.sublist_append_iff.mp hσ
  rcases List.sublist_singleton.mp hσ₂ with rfl | rfl
  · rw [List.append_nil] at hσc; exact absurd (hσc ▸ cs.bruhatLE_wordProd_of_sublist hω hσ₁) hnot
  · exact (show c * cs.simple i = cs.wordProd σ₁ by
      rw [← hσc, cs.wordProd_append, cs.wordProd_singleton, cs.simple_mul_simple_cancel_right]) ▸
      cs.bruhatLE_wordProd_of_sublist hω hσ₁
private lemma bruhatLE_simple_mul_of_not_bruhatLE {c v : W} {i : B}
    (h : cs.BruhatLE c (cs.simple i * v)) (hnot : ¬ cs.BruhatLE c v) :
    cs.BruhatLE (cs.simple i * c) v := by
  have h' : cs.BruhatLE c⁻¹ (v⁻¹ * cs.simple i) := by
    simpa only [mul_inv_rev, cs.inv_simple] using h.inv
  simpa only [mul_inv_rev, cs.inv_simple, inv_inv] using
    (bruhatLE_mul_simple_of_not_bruhatLE cs h' (fun hc ↦ hnot (cs.bruhatLE_inv_iff.mp hc))).inv

/-- **Right-multiplication Demazure transfer**: if `b ≤ a * p` and `c ≤ b * q` in Bruhat order,
then there exists `r ≤ p ⋆ q` such that `c ≤ a * r`. -/
theorem exists_bruhatLE_demazureMul_of_bruhatLE_mul {a b c p q : W}
    (hab : cs.BruhatLE b (a * p)) (hbc : cs.BruhatLE c (b * q)) :
    ∃ r : W, cs.BruhatLE r (cs.demazureMul p q) ∧ cs.BruhatLE c (a * r) := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length q = n := ⟨_, rfl⟩
  induction n generalizing c q with
  | zero =>
    obtain rfl : q = 1 := cs.length_eq_zero_iff.mp hn
    rw [mul_one] at hbc; exact ⟨p, by rw [cs.demazureMul_one], hbc.trans hab⟩
  | succ n ih =>
    obtain ⟨i, hi⟩ :=
      cs.exists_rightDescent_of_ne_one (w := q) (fun h ↦ by rw [h, cs.length_one] at hn; omega)
    set q' := q * cs.simple i with hq'_def
    have hq'_len : cs.length q' = n := by rw [hq'_def]; have := cs.isRightDescent_iff.mp hi; omega
    have hq_eq : q' * cs.simple i = q := cs.simple_mul_simple_cancel_right i
    have hq'_lt : cs.BruhatLE q' q := (cs.bruhatStep_mul_simple_of_isRightDescent i hi).bruhatLE
    have hq'_star : cs.demazureMul q' (cs.simple i) = q := by
      rw [cs.demazureMul_simple, cs.demazureRightStep_of_not_isRightDescent
        (cs.isRightDescent_iff_not_isRightDescent_mul.mp hi), hq_eq]
    by_cases hcb : cs.BruhatLE c (b * q')
    · obtain ⟨r, hr, hcar⟩ := ih hcb hq'_len
      exact ⟨r, hr.trans (demazureMul_mono_aux cs (cs.bruhatLE_refl p) hq'_lt), hcar⟩
    · have hcsi : cs.BruhatLE (c * cs.simple i) (b * q') := by
        rw [← hq_eq, ← mul_assoc] at hbc; exact bruhatLE_mul_simple_of_not_bruhatLE cs hbc hcb
      obtain ⟨r', hr', hcar'⟩ := ih hcsi hq'_len
      by_cases hdesc : cs.IsRightDescent (a * r') i
      · exact ⟨r', hr'.trans (demazureMul_mono_aux cs (cs.bruhatLE_refl p) hq'_lt), by
          simpa only [cs.simple_mul_simple_cancel_right] using
            hcar'.mul_simple_of_isRightDescent i hdesc⟩
      · refine ⟨r' * cs.simple i, ?_, by
          simpa only [cs.simple_mul_simple_cancel_right, mul_assoc] using
            hcar'.mul_simple_of_not_isRightDescent i hdesc⟩
        have h2 := demazureMul_mono_aux cs hr' (cs.bruhatLE_refl (cs.simple i))
        rw [cs.demazureMul_assoc, hq'_star] at h2
        exact (bruhatLE_mul_demazureMul cs r' (cs.simple i)).trans h2

end DemazureTransfer

/-! ### The $J$-twisted length and $J$-twisted Bruhat partial order -/

section TwistedBruhatOrder

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The **$J$-twisted length** `ʲℓ(w) = ℓ(ʲw) - ℓ(w_J) ∈ ℤ` of an element `w : W`. -/
noncomputable def twistedLength (J : Set B) (w : W) : ℤ :=
  (cs.length (cs.minimalRightCosetRep J w) : ℤ) - (cs.length (cs.leftParabolicPart J w) : ℤ)
theorem twistedLength_def (J : Set B) (w : W) :
    cs.twistedLength J w = (cs.length (cs.minimalRightCosetRep J w) : ℤ) -
      (cs.length (cs.leftParabolicPart J w) : ℤ) := (rfl)
@[simp, grind =] theorem twistedLength_one (J : Set B) : cs.twistedLength J 1 = 0 := by
  simp [twistedLength]
@[simp, grind =] theorem twistedLength_empty (w : W) : cs.twistedLength ∅ w = (cs.length w : ℤ) :=
  by simp [twistedLength]
@[simp, grind =] theorem twistedLength_univ (w : W) :
    cs.twistedLength Set.univ w = -(cs.length w : ℤ) := by simp [twistedLength]
theorem twistedLength_of_mem_parabolic {J : Set B} {w : W} (hw : w ∈ cs.parabolic J) :
    cs.twistedLength J w = -(cs.length w : ℤ) := by
  rw [twistedLength, cs.minimalRightCosetRep_eq_one_of_mem hw,
    cs.leftParabolicPart_eq_self_of_mem hw, cs.length_one]; simp
theorem twistedLength_of_not_isLeftDescent {J : Set B} {w : W}
    (hw : ∀ i ∈ J, ¬ cs.IsLeftDescent w i) : cs.twistedLength J w = (cs.length w : ℤ) := by
  rw [twistedLength, cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent hw,
    cs.leftParabolicPart_eq_one_of_not_isLeftDescent hw, cs.length_one]; simp
theorem twistedLength_mul {J : Set B} {x y : W}
    (hx : x ∈ cs.parabolic J) (hy : ∀ i ∈ J, ¬ cs.IsLeftDescent y i) :
    cs.twistedLength J (x * y) = (cs.length y : ℤ) - (cs.length x : ℤ) := by
  rw [twistedLength, cs.minimalRightCosetRep_mul_of_not_isLeftDescent hx hy,
    cs.leftParabolicPart_mul_of_not_isLeftDescent hx hy]

/-- Parity identity `ʲℓ(w) + 2 ℓ(w_J) = ℓ(w)`. -/
theorem twistedLength_add_two_mul_length_leftParabolicPart (J : Set B) (w : W) :
    cs.twistedLength J w + 2 * (cs.length (cs.leftParabolicPart J w) : ℤ) = (cs.length w : ℤ) := by
  have := cs.length_leftParabolicPart_add_length_minimalRightCosetRep J w; rw [twistedLength]; omega

/-- Bounds `-(ℓ(w) : ℤ) ≤ ʲℓ(w) ≤ (ℓ(w) : ℤ)`. -/
theorem neg_length_le_twistedLength_and_le_length (J : Set B) (w : W) :
    -(cs.length w : ℤ) ≤ cs.twistedLength J w ∧ cs.twistedLength J w ≤ (cs.length w : ℤ) := by
  have := cs.length_leftParabolicPart_add_length_minimalRightCosetRep J w; rw [twistedLength]; omega

/-- The **$J$-twisted Bruhat order** `v ≤_J w` on `W`: there exists `u ∈ cs.parabolic J` with
`w_J ≤ v_J * u⁻¹` and `u * ʲv ≤ ʲw` in the strong Bruhat order. -/
def TwistedBruhatLE (J : Set B) (v w : W) : Prop :=
  ∃ u ∈ cs.parabolic J,
    cs.BruhatLE (cs.leftParabolicPart J w) (cs.leftParabolicPart J v * u⁻¹) ∧
      cs.BruhatLE (u * cs.minimalRightCosetRep J v) (cs.minimalRightCosetRep J w)
theorem twistedBruhatLE_def (J : Set B) (v w : W) :
    cs.TwistedBruhatLE J v w = (∃ u ∈ cs.parabolic J,
      cs.BruhatLE (cs.leftParabolicPart J w) (cs.leftParabolicPart J v * u⁻¹) ∧
        cs.BruhatLE (u * cs.minimalRightCosetRep J v) (cs.minimalRightCosetRep J w)) := (rfl)
@[grind =] theorem twistedBruhatLE_iff {J : Set B} {v w : W} :
    cs.TwistedBruhatLE J v w ↔ ∃ u ∈ cs.parabolic J,
      cs.BruhatLE (cs.leftParabolicPart J w) (cs.leftParabolicPart J v * u⁻¹) ∧
        cs.BruhatLE (u * cs.minimalRightCosetRep J v) (cs.minimalRightCosetRep J w) := Iff.rfl

/-- Strict $J$-twisted Bruhat order: `v <_J w` when `cs.TwistedBruhatLE J v w` and `v ≠ w`. -/
def TwistedBruhatLT (J : Set B) (v w : W) : Prop := cs.TwistedBruhatLE J v w ∧ v ≠ w
theorem twistedBruhatLT_def (J : Set B) (v w : W) :
    cs.TwistedBruhatLT J v w = (cs.TwistedBruhatLE J v w ∧ v ≠ w) := (rfl)
@[grind =] theorem twistedBruhatLT_iff {J : Set B} {v w : W} :
    cs.TwistedBruhatLT J v w ↔ cs.TwistedBruhatLE J v w ∧ v ≠ w := Iff.rfl
@[refl] theorem twistedBruhatLE_refl (J : Set B) (w : W) : cs.TwistedBruhatLE J w w :=
  ⟨1, one_mem _, by simp [cs.bruhatLE_refl], by simp [cs.bruhatLE_refl]⟩

section TwistedBruhatDot

variable {cs}

/-- **Monotonicity of $J$-twisted length** along `cs.TwistedBruhatLE J`. -/
theorem TwistedBruhatLE.twistedLength_le {J : Set B} {v w : W}
    (h : cs.TwistedBruhatLE J v w) : cs.twistedLength J v ≤ cs.twistedLength J w := by
  obtain ⟨u, hu, hJ, hR⟩ := h
  have h1 := hJ.length_le.trans (cs.length_mul_le _ _); rw [cs.length_inv] at h1
  have := cs.length_mul_of_forall_not_isLeftDescent hu
    (cs.not_isLeftDescent_minimalRightCosetRep J v)
  have := hR.length_le; rw [twistedLength, twistedLength]; omega

/-- **Strict monotonicity of $J$-twisted length**: `v ≤_J w` with `v ≠ w` implies
`ʲℓ(v) < ʲℓ(w)`. -/
theorem TwistedBruhatLE.twistedLength_lt_of_ne {J : Set B} {v w : W}
    (h : cs.TwistedBruhatLE J v w) (hne : v ≠ w) :
    cs.twistedLength J v < cs.twistedLength J w := by
  refine lt_of_le_of_ne h.twistedLength_le fun heq ↦ hne ?_
  obtain ⟨u, hu, hJ, hR⟩ := h
  have h1 := hJ.length_le.trans (cs.length_mul_le _ _); rw [cs.length_inv] at h1
  have := cs.length_mul_of_forall_not_isLeftDescent hu
    (cs.not_isLeftDescent_minimalRightCosetRep J v)
  have := hR.length_le; rw [twistedLength, twistedLength] at heq
  have hR_eq : u * cs.minimalRightCosetRep J v = cs.minimalRightCosetRep J w := by
    by_contra hneR; have := hR.length_lt_of_ne hneR; omega
  have hu1 : u = 1 := by
    have hL := cs.leftParabolicPart_mul_of_not_isLeftDescent hu
      (cs.not_isLeftDescent_minimalRightCosetRep J v)
    rw [hR_eq, cs.leftParabolicPart_eq_one_of_not_isLeftDescent
      (cs.not_isLeftDescent_minimalRightCosetRep J w)] at hL
    exact hL.symm
  subst hu1; rw [one_mul] at hR_eq; rw [inv_one, mul_one] at hJ
  have hJ_eq : cs.leftParabolicPart J w = cs.leftParabolicPart J v := by
    by_contra hneJ; have := hJ.length_lt_of_ne hneJ; rw [cs.length_one] at h1; omega
  rw [← cs.leftParabolicPart_mul_minimalRightCosetRep J v,
    ← cs.leftParabolicPart_mul_minimalRightCosetRep J w, hJ_eq, hR_eq]

/-- **Antisymmetry of the $J$-twisted Bruhat order.** -/
theorem TwistedBruhatLE.antisymm {J : Set B} {v w : W}
    (h₁ : cs.TwistedBruhatLE J v w) (h₂ : cs.TwistedBruhatLE J w v) : v = w := by
  by_contra hne
  exact lt_irrefl _
    ((h₁.twistedLength_lt_of_ne hne).trans (h₂.twistedLength_lt_of_ne (Ne.symm hne)))

/-- **Transitivity of the $J$-twisted Bruhat order**, proved unconditionally via
right-multiplication Demazure transfer. -/
@[trans] theorem TwistedBruhatLE.trans {J : Set B} {x y z : W}
    (hxy : cs.TwistedBruhatLE J x y) (hyz : cs.TwistedBruhatLE J y z) :
    cs.TwistedBruhatLE J x z := by
  obtain ⟨u₁, hu₁, hJ₁, hR₁⟩ := hxy; obtain ⟨u₂, hu₂, hJ₂, hR₂⟩ := hyz
  obtain ⟨r, hr, hzr⟩ := cs.exists_bruhatLE_demazureMul_of_bruhatLE_mul hJ₁ hJ₂
  have hr_inv : cs.BruhatLE r⁻¹ (cs.demazureMul u₂ u₁) := by
    simpa only [cs.inv_demazureMul, inv_inv] using hr.inv
  have hu21 : cs.demazureMul u₂ u₁ ∈ cs.parabolic J := demazureMul_mem_parabolic_aux cs hu₂ hu₁
  have hu_mem : r⁻¹ ∈ cs.parabolic J := cs.mem_parabolic_of_bruhatLE hu21 hr_inv
  refine ⟨r⁻¹, hu_mem, by rwa [inv_inv], ((mul_minimalRightCosetRep_mono cs hu_mem hu21
    (cs.not_isLeftDescent_minimalRightCosetRep J x) hr_inv).trans ?_).trans hR₂⟩
  rw [← demazureMul_eq_mul_of_length_add_aux cs (cs.length_mul_of_forall_not_isLeftDescent hu21
      (cs.not_isLeftDescent_minimalRightCosetRep J x)), cs.demazureMul_assoc,
    demazureMul_eq_mul_of_length_add_aux cs (cs.length_mul_of_forall_not_isLeftDescent hu₁
      (cs.not_isLeftDescent_minimalRightCosetRep J x)),
    ← demazureMul_eq_mul_of_length_add_aux cs (cs.length_mul_of_forall_not_isLeftDescent hu₂
      (cs.not_isLeftDescent_minimalRightCosetRep J y))]
  exact demazureMul_mono_aux cs (cs.bruhatLE_refl u₂) hR₁

/-- Projection to minimal right-coset representatives is monotone from `cs.TwistedBruhatLE J` to
`cs.BruhatLE`. -/
theorem TwistedBruhatLE.minimalRightCosetRep {J : Set B} {v w : W}
    (h : cs.TwistedBruhatLE J v w) :
    cs.BruhatLE (cs.minimalRightCosetRep J v) (cs.minimalRightCosetRep J w) := by
  obtain ⟨u, hu, -, hR⟩ := h
  exact (cs.bruhatLE_mul_of_not_isLeftDescent hu
    (cs.not_isLeftDescent_minimalRightCosetRep J v)).trans hR

end TwistedBruhatDot

/-- The **$J$-twisted Bruhat partial order** as a `PartialOrder W`. -/
@[instance_reducible]
def twistedBruhatPartialOrder (J : Set B) : PartialOrder W where
  le := cs.TwistedBruhatLE J
  le_refl := cs.twistedBruhatLE_refl J
  le_trans _ _ _ := TwistedBruhatLE.trans
  le_antisymm _ _ := TwistedBruhatLE.antisymm

@[simp] theorem twistedBruhatPartialOrder_le (J : Set B) :
    (cs.twistedBruhatPartialOrder J).le = cs.TwistedBruhatLE J := (rfl)
@[simp] theorem twistedBruhatPartialOrder_lt (J : Set B) {v w : W} :
    (cs.twistedBruhatPartialOrder J).lt v w ↔ cs.TwistedBruhatLE J v w ∧ v ≠ w :=
  @lt_iff_le_and_ne W (cs.twistedBruhatPartialOrder J) v w

/-- For `J = ∅`, `≤_J` coincides with the ordinary strong Bruhat order. -/
@[simp, grind =] theorem twistedBruhatLE_empty_iff {v w : W} :
    cs.TwistedBruhatLE ∅ v w ↔ cs.BruhatLE v w := by
  rw [twistedBruhatLE_iff]
  simp only [cs.parabolic_empty, Subgroup.mem_bot, exists_eq_left, cs.leftParabolicPart_empty,
    cs.minimalRightCosetRep_empty, inv_one, one_mul, cs.bruhatLE_refl, true_and]

/-- For `J = Set.univ`, `≤_J` coincides with the opposite of the ordinary Bruhat order. -/
@[simp, grind =] theorem twistedBruhatLE_univ_iff {v w : W} :
    cs.TwistedBruhatLE Set.univ v w ↔ cs.BruhatLE w v := by
  rw [twistedBruhatLE_iff]
  simp only [cs.parabolic_univ, Subgroup.mem_top, true_and, cs.leftParabolicPart_univ,
    cs.minimalRightCosetRep_univ, mul_one, cs.bruhatLE_one_iff, exists_eq_right, inv_one]

/-- When `w ∈ ʲW`, `v ≤_J w` holds if and only if `ʲv ≤ w` in ordinary Bruhat order. -/
theorem twistedBruhatLE_of_not_isLeftDescent_right {J : Set B} {v w : W}
    (hw : ∀ i ∈ J, ¬ cs.IsLeftDescent w i) :
    cs.TwistedBruhatLE J v w ↔ cs.BruhatLE (cs.minimalRightCosetRep J v) w :=
  ⟨fun h ↦ by
    have := h.minimalRightCosetRep
    rwa [cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent hw] at this, fun h ↦
    ⟨1, one_mem _,
      by rw [cs.leftParabolicPart_eq_one_of_not_isLeftDescent hw]; exact cs.one_bruhatLE _,
      by rwa [one_mul, cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent hw]⟩⟩

/-- Every element `w : W` lies below its minimal right-coset representative `ʲw` in `≤_J`. -/
theorem twistedBruhatLE_minimalRightCosetRep (J : Set B) (w : W) :
    cs.TwistedBruhatLE J w (cs.minimalRightCosetRep J w) :=
  (cs.twistedBruhatLE_of_not_isLeftDescent_right
    (cs.not_isLeftDescent_minimalRightCosetRep J w)).mpr (cs.bruhatLE_refl _)

/-- On minimal right-coset representatives `ʲW`, `≤_J` coincides with ordinary Bruhat order. -/
theorem twistedBruhatLE_iff_of_not_isLeftDescent {J : Set B} {v w : W}
    (hv : ∀ i ∈ J, ¬ cs.IsLeftDescent v i) (hw : ∀ i ∈ J, ¬ cs.IsLeftDescent w i) :
    cs.TwistedBruhatLE J v w ↔ cs.BruhatLE v w := by
  rw [cs.twistedBruhatLE_of_not_isLeftDescent_right hw,
    cs.minimalRightCosetRep_eq_self_of_not_isLeftDescent hv]

/-- On `cs.parabolic J`, `≤_J` coincides with the opposite of the ordinary Bruhat order. -/
theorem twistedBruhatLE_iff_of_mem_parabolic {J : Set B} {v w : W}
    (hv : v ∈ cs.parabolic J) (hw : w ∈ cs.parabolic J) :
    cs.TwistedBruhatLE J v w ↔ cs.BruhatLE w v := by
  rw [twistedBruhatLE_iff]
  simp only [cs.leftParabolicPart_eq_self_of_mem hv, cs.leftParabolicPart_eq_self_of_mem hw,
    cs.minimalRightCosetRep_eq_one_of_mem hv, cs.minimalRightCosetRep_eq_one_of_mem hw,
    mul_one, cs.bruhatLE_one_iff]
  exact ⟨by rintro ⟨u, -, hJ, rfl⟩; simpa using hJ, fun h ↦ ⟨1, one_mem _, by simpa using h, rfl⟩⟩

/-- Within a single right coset `W_J · y` (`ʲv = ʲw`), `v ≤_J w` holds iff `w_J ≤ v_J`. -/
theorem twistedBruhatLE_iff_of_minimalRightCosetRep_eq {J : Set B} {v w : W}
    (h : cs.minimalRightCosetRep J v = cs.minimalRightCosetRep J w) :
    cs.TwistedBruhatLE J v w ↔
      cs.BruhatLE (cs.leftParabolicPart J w) (cs.leftParabolicPart J v) := by
  refine ⟨?_, fun hJ ↦ ⟨1, one_mem _, by simpa using hJ, by rw [one_mul, h]⟩⟩
  rintro ⟨u, hu, hJ, hR⟩; rw [h] at hR
  have := cs.length_mul_of_forall_not_isLeftDescent hu
    (cs.not_isLeftDescent_minimalRightCosetRep J w)
  have := hR.length_le; obtain rfl : u = 1 := cs.length_eq_zero_iff.mp (by omega); simpa using hJ

/-- Every element of `W_J` precedes every element of `ʲW` in `≤_J`. -/
theorem twistedBruhatLE_of_mem_parabolic_of_not_isLeftDescent {J : Set B} {v w : W}
    (hv : v ∈ cs.parabolic J) (hw : ∀ i ∈ J, ¬ cs.IsLeftDescent w i) :
    cs.TwistedBruhatLE J v w := by
  rw [cs.twistedBruhatLE_of_not_isLeftDescent_right hw, cs.minimalRightCosetRep_eq_one_of_mem hv]
  exact cs.one_bruhatLE w

/-- **Finite-parabolic length formula**: when `cs.parabolic J` is finite with longest element
`w₀^J`, `ʲℓ(w) = ℓ(w₀^J * w) - ℓ(w₀^J)`. -/
theorem twistedLength_eq_sub_of_finite_parabolic {J : Set B} [Finite (cs.parabolic J)] (w : W) :
    let wJ : W := ((cs.parabolicSystem J).longestElement : W)
    cs.twistedLength J w = (cs.length (wJ * w) : ℤ) - (cs.length wJ : ℤ) := by
  intro wJ; set wJSub : cs.parabolic J := (cs.parabolicSystem J).longestElement
  have hcomp := (cs.parabolicSystem J).isLongest_longestElement.length_mul_left_add_length
    ⟨cs.leftParabolicPart J w, cs.leftParabolicPart_mem J w⟩
  rw [cs.parabolicSystem_length, cs.parabolicSystem_length, cs.parabolicSystem_length] at hcomp
  have hlen : cs.length (wJ * w) =
      cs.length (wJ * cs.leftParabolicPart J w) + cs.length (cs.minimalRightCosetRep J w) := by
    rw [show wJ * w = (wJ * cs.leftParabolicPart J w) * cs.minimalRightCosetRep J w by
      rw [mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep]]
    exact cs.length_mul_of_forall_not_isLeftDescent (mul_mem wJSub.property
        (cs.leftParabolicPart_mem J w))
      (cs.not_isLeftDescent_minimalRightCosetRep J w)
  change cs.length (wJ * cs.leftParabolicPart J w) + cs.length (cs.leftParabolicPart J w) =
    cs.length wJ at hcomp
  rw [twistedLength]; omega

/-- **Finite-parabolic equivalence**: when `cs.parabolic J` is finite with longest element `w₀^J`,
`v ≤_J w` holds if and only if `w₀^J * v ≤ w₀^J * w` in ordinary Bruhat order. -/
theorem twistedBruhatLE_iff_bruhatLE_longestElement_mul {J : Set B} [Finite (cs.parabolic J)]
    (v w : W) :
    let wJ : W := ((cs.parabolicSystem J).longestElement : W)
    cs.TwistedBruhatLE J v w ↔ cs.BruhatLE (wJ * v) (wJ * w) := by
  intro wJ; set wJSub : cs.parabolic J := (cs.parabolicSystem J).longestElement
  have hlong := (cs.parabolicSystem J).isLongest_longestElement
  have hfac : ∀ x : W, wJ * x = (wJ * cs.leftParabolicPart J x) * cs.minimalRightCosetRep J x :=
    fun x ↦ by rw [mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep]
  constructor
  · rintro ⟨u, hu, hJ, hR⟩
    have hrev : cs.BruhatLE (wJ * (cs.leftParabolicPart J v * u⁻¹))
        (wJ * cs.leftParabolicPart J w) :=
      cs.parabolicSystem_bruhatLE_iff.mp <| hlong.bruhatLE_mul_left_iff.mpr <|
        (cs.parabolicSystem_bruhatLE_iff (u := ⟨_, cs.leftParabolicPart_mem J w⟩)
          (v := ⟨_, mul_mem (cs.leftParabolicPart_mem J v) (inv_mem hu)⟩)).mpr hJ
    rw [hfac v, hfac w, show (wJ * cs.leftParabolicPart J v) * cs.minimalRightCosetRep J v =
      (wJ * (cs.leftParabolicPart J v * u⁻¹)) * (u * cs.minimalRightCosetRep J v) by group,
      ← demazureMul_eq_mul_of_length_add_aux cs (cs.length_mul_of_forall_not_isLeftDescent
        (mul_mem wJSub.property (cs.leftParabolicPart_mem J w))
        (cs.not_isLeftDescent_minimalRightCosetRep J w))]
    exact (bruhatLE_mul_demazureMul cs _ _).trans (demazureMul_mono_aux cs hrev hR)
  · intro hle; rw [hfac v, hfac w] at hle
    obtain ⟨a, b, ha, hb, heq⟩ := exists_mul_eq_of_bruhatLE_mul cs hle
    have ha_mem := cs.mem_parabolic_of_bruhatLE (mul_mem wJSub.property
        (cs.leftParabolicPart_mem J w)) ha
    set u : W := a⁻¹ * (wJ * cs.leftParabolicPart J v)
    have hu_mem : u ∈ cs.parabolic J :=
      mul_mem (inv_mem ha_mem) (mul_mem wJSub.property (cs.leftParabolicPart_mem J v))
    refine ⟨u, hu_mem, ?_, (show u * cs.minimalRightCosetRep J v = b by
      dsimp only [u]; rw [mul_assoc, heq, inv_mul_cancel_left]) ▸ hb⟩
    have ha_eq : wJ * (cs.leftParabolicPart J v * u⁻¹) = a := by simp only [u]; group
    have h1 : (cs.parabolicSystem J).BruhatLE
        (wJSub * ⟨cs.leftParabolicPart J v * u⁻¹,
          mul_mem (cs.leftParabolicPart_mem J v) (inv_mem hu_mem)⟩)
        (wJSub * ⟨cs.leftParabolicPart J w, cs.leftParabolicPart_mem J w⟩) := by
      rw [cs.parabolicSystem_bruhatLE_iff]
      change cs.BruhatLE (wJ * (cs.leftParabolicPart J v * u⁻¹)) (wJ * cs.leftParabolicPart J w)
      rwa [ha_eq]
    exact cs.parabolicSystem_bruhatLE_iff.mp (hlong.bruhatLE_mul_left_iff.mp h1)

/-- When `cs.parabolic J` is finite, left multiplication by `w₀^J` defines an order isomorphism
between `(W, ≤_J)` and `(W, ≤)`. -/
noncomputable def twistedBruhatOrderIsoOfFiniteParabolic {J : Set B}
    [Finite (cs.parabolic J)] :
    @OrderIso W W (cs.twistedBruhatPartialOrder J).toLE cs.bruhatPartialOrder.toLE :=
  let wJ : W := ((cs.parabolicSystem J).longestElement : W)
  have hinv : ∀ w : W, wJ * (wJ * w) = w := fun w ↦ by
    have hmul : wJ * wJ = 1 :=
      congrArg Subtype.val (cs.parabolicSystem J).isLongest_longestElement.mul_self
    rw [← mul_assoc, hmul, one_mul]
  ⟨⟨(wJ * ·), (wJ * ·), hinv, hinv⟩, fun {v w} ↦ by
    rw [cs.bruhatPartialOrder_le, cs.twistedBruhatPartialOrder_le]
    exact (cs.twistedBruhatLE_iff_bruhatLE_longestElement_mul v w).symm⟩

end TwistedBruhatOrder

/-! ### Interval finiteness, lifting properties, and gradedness of $(W, \le_J)$ -/

section IntervalAndLifting

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The closed $J$-twisted Bruhat interval `[v, w]_J = {x : W | v ≤_J x ∧ x ≤_J w}`. -/
def twistedBruhatInterval (J : Set B) (v w : W) : Set W :=
  {x : W | cs.TwistedBruhatLE J v x ∧ cs.TwistedBruhatLE J x w}
theorem twistedBruhatInterval_def (J : Set B) (v w : W) :
    cs.twistedBruhatInterval J v w =
      {x : W | cs.TwistedBruhatLE J v x ∧ cs.TwistedBruhatLE J x w} := (rfl)
@[simp, grind =] theorem mem_twistedBruhatInterval {J : Set B} {v w x : W} :
    x ∈ cs.twistedBruhatInterval J v w ↔
      cs.TwistedBruhatLE J v x ∧ cs.TwistedBruhatLE J x w := Iff.rfl

/-- **Unconditional local finiteness of `(W, ≤_J)`**: every closed $J$-twisted Bruhat interval
`[v, w]_J` is finite in an arbitrary (possibly infinite) Coxeter group. -/
theorem finite_twistedBruhatInterval (J : Set B) (v w : W) :
    (cs.twistedBruhatInterval J v w).Finite := by
  let S : Set W := {y : W | cs.BruhatLE y (cs.minimalRightCosetRep J w)}
  have hS_fin : S.Finite := cs.finite_bruhatInterval_lower (cs.minimalRightCosetRep J w)
  have hA_fin : (⋃ u ∈ S, {z : W | cs.BruhatLE z (cs.leftParabolicPart J v * u⁻¹)}).Finite :=
    hS_fin.biUnion fun u _ ↦ cs.finite_bruhatInterval_lower (cs.leftParabolicPart J v * u⁻¹)
  refine ((hA_fin.prod hS_fin).image (fun p : W × W ↦ p.1 * p.2)).subset fun x ⟨hvx, hxw⟩ ↦ ?_
  obtain ⟨u, hu, hJ, hR⟩ := hvx
  have hxR : cs.minimalRightCosetRep J x ∈ S := hxw.minimalRightCosetRep
  have huS : u ∈ S := ((cs.bruhatLE_mul_right_of_not_isLeftDescent hu
    (cs.not_isLeftDescent_minimalRightCosetRep J v)).trans hR).trans hxR
  exact ⟨(cs.leftParabolicPart J x, cs.minimalRightCosetRep J x),
    ⟨Set.mem_biUnion huS hJ, hxR⟩, cs.leftParabolicPart_mul_minimalRightCosetRep J x⟩

/-! #### Left multiplication by $s_j$ ($j \in J$) -/

/-- For `j ∈ J`, `j` is a left descent of `w` iff `j` is a left descent of `w_J`. -/
theorem isLeftDescent_iff_leftParabolicPart {J : Set B} {j : B} (hj : j ∈ J) (w : W) :
    cs.IsLeftDescent w j ↔ cs.IsLeftDescent (cs.leftParabolicPart J w) j := by
  have h1 := cs.length_leftParabolicPart_add_length_minimalRightCosetRep J w
  have h2 := cs.length_leftParabolicPart_add_length_minimalRightCosetRep J (cs.simple j * w)
  rw [cs.leftParabolicPart_mul_left_of_mem (cs.simple_mem_parabolic hj),
    cs.minimalRightCosetRep_mul_left_of_mem (cs.simple_mem_parabolic hj)] at h2
  rw [IsLeftDescent, IsLeftDescent]; omega

/-- For `j ∈ J` a left descent of `w`, `w ≤_J sⱼ * w` and `ʲℓ(sⱼ * w) = ʲℓ(w) + 1`. -/
theorem twistedBruhatLE_simple_mul_of_isLeftDescent {J : Set B} {j : B} {w : W}
    (hj : j ∈ J) (hd : cs.IsLeftDescent w j) :
    cs.TwistedBruhatLE J w (cs.simple j * w) ∧
      cs.twistedLength J (cs.simple j * w) = cs.twistedLength J w + 1 := by
  have hlt := cs.isLeftDescent_iff.mp ((cs.isLeftDescent_iff_leftParabolicPart hj w).mp hd)
  have hmem := cs.simple_mem_parabolic hj
  have hm := cs.minimalRightCosetRep_mul_left_of_mem (w := w) hmem
  have hl := cs.leftParabolicPart_mul_left_of_mem (w := w) hmem
  refine ⟨?_, by rw [twistedLength, twistedLength, hl, hm]; omega⟩
  rw [cs.twistedBruhatLE_iff_of_minimalRightCosetRep_eq hm.symm, hl]
  simpa only [cs.simple_mul_simple_cancel_left] using
    (cs.bruhatStep_simple_mul j (w := cs.simple j * cs.leftParabolicPart J w)
      (by rw [cs.simple_mul_simple_cancel_left]; omega)).bruhatLE

/-- For `j ∈ J` not a left descent of `w`, `sⱼ * w ≤_J w` and `ʲℓ(sⱼ * w) + 1 = ʲℓ(w)`. -/
theorem simple_mul_twistedBruhatLE_of_not_isLeftDescent {J : Set B} {j : B} {w : W}
    (hj : j ∈ J) (hd : ¬ cs.IsLeftDescent w j) :
    cs.TwistedBruhatLE J (cs.simple j * w) w ∧
      cs.twistedLength J (cs.simple j * w) + 1 = cs.twistedLength J w := by
  have hd' : cs.IsLeftDescent (cs.simple j * w) j := cs.isLeftDescent_iff.mpr <| by
    rw [cs.simple_mul_simple_cancel_left]; exact (cs.not_isLeftDescent_iff.mp hd).symm
  have h := cs.twistedBruhatLE_simple_mul_of_isLeftDescent hj hd'
  rw [cs.simple_mul_simple_cancel_left] at h; exact ⟨h.1, h.2.symm⟩

section LeftLiftingDot
variable {cs}

/-- Left lifting for `j ∈ J`: `v ≤_J w` and `¬ IsLeftDescent w j` imply `sⱼ * v ≤_J w`. -/
theorem TwistedBruhatLE.simple_mul_of_not_isLeftDescent {J : Set B} {j : B} {v w : W}
    (h : cs.TwistedBruhatLE J v w) (hj : j ∈ J) (hw : ¬ cs.IsLeftDescent w j) :
    cs.TwistedBruhatLE J (cs.simple j * v) w := by
  obtain ⟨u, hu, hJ, hR⟩ := h
  refine ⟨u, hu, ?_, by rwa [cs.minimalRightCosetRep_mul_left_of_mem (cs.simple_mem_parabolic hj)]⟩
  rw [cs.leftParabolicPart_mul_left_of_mem (cs.simple_mem_parabolic hj), mul_assoc]
  exact hJ.bruhatLE_simple_mul ((cs.isLeftDescent_iff_leftParabolicPart hj w).not.mp hw)

/-- Left lifting for `j ∈ J`: `v ≤_J w` and `IsLeftDescent v j` imply `v ≤_J sⱼ * w`. -/
theorem TwistedBruhatLE.twistedBruhatLE_simple_mul_of_isLeftDescent {J : Set B} {j : B} {v w : W}
    (h : cs.TwistedBruhatLE J v w) (hj : j ∈ J) (hv : cs.IsLeftDescent v j) :
    cs.TwistedBruhatLE J v (cs.simple j * w) := by
  by_cases hw : cs.IsLeftDescent w j
  · exact h.trans (cs.twistedBruhatLE_simple_mul_of_isLeftDescent hj hw).1
  · obtain ⟨u, hu, hJ, hR⟩ := h; have hmem := cs.simple_mem_parabolic hj
    by_cases hvu : cs.IsLeftDescent (cs.leftParabolicPart J v * u⁻¹) j
    · exact ⟨u, hu, by rw [cs.leftParabolicPart_mul_left_of_mem hmem]; exact
        hJ.simple_mul_of_isLeftDescent j hvu, by rwa [cs.minimalRightCosetRep_mul_left_of_mem hmem]⟩
    · have hlt := cs.isLeftDescent_iff.mp ((cs.isLeftDescent_iff_leftParabolicPart hj v).mp hv)
      have hv'_le : cs.BruhatLE (cs.simple j * cs.leftParabolicPart J v)
          (cs.leftParabolicPart J v * 1) := by
        rw [mul_one]; simpa only [cs.simple_mul_simple_cancel_left] using
          (cs.bruhatStep_simple_mul j (w := cs.simple j * cs.leftParabolicPart J v)
            (by rw [cs.simple_mul_simple_cancel_left]; omega)).bruhatLE
      obtain ⟨r, hr, hwr⟩ := cs.exists_bruhatLE_demazureMul_of_bruhatLE_mul hv'_le
        (show cs.BruhatLE (cs.simple j * cs.leftParabolicPart J w)
          ((cs.simple j * cs.leftParabolicPart J v) * u⁻¹) by
          rw [mul_assoc]; exact hJ.simple_mul_of_not_isLeftDescent j hvu)
      rw [cs.one_demazureMul] at hr
      have hr_inv : cs.BruhatLE r⁻¹ u := by simpa using hr.inv
      have hr_mem : r⁻¹ ∈ cs.parabolic J := cs.mem_parabolic_of_bruhatLE hu hr_inv
      refine ⟨r⁻¹, hr_mem, by rwa [cs.leftParabolicPart_mul_left_of_mem hmem, inv_inv], ?_⟩
      rw [cs.minimalRightCosetRep_mul_left_of_mem hmem]
      exact (mul_minimalRightCosetRep_mono cs hr_mem hu
        (cs.not_isLeftDescent_minimalRightCosetRep J v) hr_inv).trans hR

/-- Left lifting for `j ∈ J`: `v ≤_J w` and `IsLeftDescent w j` imply `sⱼ * v ≤_J sⱼ * w`. -/
theorem TwistedBruhatLE.simple_mul_simple_mul_of_isLeftDescent {J : Set B} {j : B} {v w : W}
    (h : cs.TwistedBruhatLE J v w) (hj : j ∈ J) (hw : cs.IsLeftDescent w j) :
    cs.TwistedBruhatLE J (cs.simple j * v) (cs.simple j * w) := by
  obtain ⟨u, hu, hJ, hR⟩ := h; have hmem := cs.simple_mem_parabolic hj
  refine ⟨u, hu, ?_, by rwa [cs.minimalRightCosetRep_mul_left_of_mem hmem,
    cs.minimalRightCosetRep_mul_left_of_mem hmem]⟩
  rw [cs.leftParabolicPart_mul_left_of_mem hmem, cs.leftParabolicPart_mul_left_of_mem hmem,
    mul_assoc]
  exact hJ.simple_mul_simple_mul_of_isLeftDescent
    ((cs.isLeftDescent_iff_leftParabolicPart hj w).mp hw)

end LeftLiftingDot

/-! #### Right multiplication by any $s_i$ ($i \in B$) and the right lifting property -/

/-- `i` is a **$J$-twisted right descent** of `w` when `ʲℓ(w * sᵢ) < ʲℓ(w)`. -/
def IsTwistedRightDescent (J : Set B) (w : W) (i : B) : Prop :=
  cs.twistedLength J (w * cs.simple i) < cs.twistedLength J w
theorem isTwistedRightDescent_def (J : Set B) (w : W) (i : B) :
    cs.IsTwistedRightDescent J w i =
      (cs.twistedLength J (w * cs.simple i) < cs.twistedLength J w) := (rfl)

private lemma mul_simple_decomp_cases (J : Set B) (w : W) (i : B) :
    ((∀ j ∈ J, ¬ cs.IsLeftDescent (cs.minimalRightCosetRep J w * cs.simple i) j) ∧
      cs.leftParabolicPart J (w * cs.simple i) = cs.leftParabolicPart J w ∧
      cs.minimalRightCosetRep J (w * cs.simple i) = cs.minimalRightCosetRep J w * cs.simple i ∧
      (cs.IsTwistedRightDescent J w i ↔ cs.IsRightDescent (cs.minimalRightCosetRep J w) i)) ∨
    (∃ k ∈ J, cs.minimalRightCosetRep J w * cs.simple i =
        cs.simple k * cs.minimalRightCosetRep J w ∧
      cs.leftParabolicPart J (w * cs.simple i) = cs.leftParabolicPart J w * cs.simple k ∧
      cs.minimalRightCosetRep J (w * cs.simple i) = cs.minimalRightCosetRep J w ∧
      (cs.IsTwistedRightDescent J w i ↔ ¬ cs.IsRightDescent (cs.leftParabolicPart J w) k)) := by
  have hw_eq : w * cs.simple i =
      cs.leftParabolicPart J w * (cs.minimalRightCosetRep J w * cs.simple i) := by
    rw [← mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep]
  rcases cs.mul_simple_not_isLeftDescent_or_exists_eq_simple_mul
      (cs.not_isLeftDescent_minimalRightCosetRep J w) i with hmin | ⟨k, hk, heq⟩
  · have hJ := hw_eq ▸ cs.leftParabolicPart_mul_of_not_isLeftDescent
      (cs.leftParabolicPart_mem J w) hmin
    have hR := hw_eq ▸ cs.minimalRightCosetRep_mul_of_not_isLeftDescent
      (cs.leftParabolicPart_mem J w) hmin
    refine Or.inl ⟨hmin, hJ, hR, ?_⟩
    rw [IsTwistedRightDescent, IsRightDescent, twistedLength, twistedLength, hJ, hR]; omega
  · have hw_eq' : w * cs.simple i =
        (cs.leftParabolicPart J w * cs.simple k) * cs.minimalRightCosetRep J w := by
      rw [hw_eq, heq, ← mul_assoc]
    have hmem := mul_mem (cs.leftParabolicPart_mem J w) (cs.simple_mem_parabolic hk)
    have hJ := hw_eq' ▸ cs.leftParabolicPart_mul_of_not_isLeftDescent hmem
      (cs.not_isLeftDescent_minimalRightCosetRep J w)
    have hR := hw_eq' ▸ cs.minimalRightCosetRep_mul_of_not_isLeftDescent hmem
      (cs.not_isLeftDescent_minimalRightCosetRep J w)
    refine Or.inr ⟨k, hk, heq, hJ, hR, ?_⟩
    rw [IsTwistedRightDescent, twistedLength, twistedLength, hJ, hR]
    by_cases hd : cs.IsRightDescent (cs.leftParabolicPart J w) k
    · have := cs.isRightDescent_iff.mp hd; simp [hd]; omega
    · have := cs.not_isRightDescent_iff.mp hd; simp [hd]; omega

/-- Dichotomy for right multiplication by `cs.simple i` on `cs.twistedLength J` and `≤_J`. -/
theorem twistedBruhatLE_mul_simple_or_mul_simple_twistedBruhatLE (J : Set B) (w : W) (i : B) :
    (cs.TwistedBruhatLE J (w * cs.simple i) w ∧
      cs.twistedLength J (w * cs.simple i) + 1 = cs.twistedLength J w) ∨
    (cs.TwistedBruhatLE J w (w * cs.simple i) ∧
      cs.twistedLength J w + 1 = cs.twistedLength J (w * cs.simple i)) := by
  rcases mul_simple_decomp_cases cs J w i with ⟨-, hJ, hR, -⟩ | ⟨k, -, -, hJ, hR, -⟩
  · by_cases hd : cs.IsRightDescent (cs.minimalRightCosetRep J w) i
    · exact Or.inl ⟨⟨1, one_mem _, by simp [hJ, cs.bruhatLE_refl], by
          rw [one_mul, hR]; exact (cs.bruhatStep_mul_simple_of_isRightDescent i hd).bruhatLE⟩, by
        rw [twistedLength, twistedLength, hJ, hR]; have := cs.isRightDescent_iff.mp hd; omega⟩
    · exact Or.inr ⟨⟨1, one_mem _, by simp [hJ, cs.bruhatLE_refl], by
          rw [one_mul, hR]; exact (cs.bruhatStep_mul_simple i
            (by rw [cs.not_isRightDescent_iff.mp hd]; exact Nat.lt_succ_self _)).bruhatLE⟩, by
        rw [twistedLength, twistedLength, hJ, hR]; have := cs.not_isRightDescent_iff.mp hd; omega⟩
  · by_cases hd : cs.IsRightDescent (cs.leftParabolicPart J w) k
    · exact Or.inr ⟨by
        rw [cs.twistedBruhatLE_iff_of_minimalRightCosetRep_eq hR.symm, hJ]
        exact (cs.bruhatStep_mul_simple_of_isRightDescent k hd).bruhatLE, by
        rw [twistedLength, twistedLength, hJ, hR]; have := cs.isRightDescent_iff.mp hd; omega⟩
    · exact Or.inl ⟨by
        rw [cs.twistedBruhatLE_iff_of_minimalRightCosetRep_eq hR, hJ]
        exact (cs.bruhatStep_mul_simple k
          (by rw [cs.not_isRightDescent_iff.mp hd]; exact Nat.lt_succ_self _)).bruhatLE, by
        rw [twistedLength, twistedLength, hJ, hR]; have := cs.not_isRightDescent_iff.mp hd; omega⟩

theorem isTwistedRightDescent_iff {J : Set B} {w : W} {i : B} :
    cs.IsTwistedRightDescent J w i ↔
      cs.twistedLength J (w * cs.simple i) + 1 = cs.twistedLength J w := by
  rcases cs.twistedBruhatLE_mul_simple_or_mul_simple_twistedBruhatLE J w i with
    ⟨-, h⟩ | ⟨-, h⟩ <;> rw [IsTwistedRightDescent] <;> omega
theorem not_isTwistedRightDescent_iff {J : Set B} {w : W} {i : B} :
    ¬ cs.IsTwistedRightDescent J w i ↔
      cs.twistedLength J w + 1 = cs.twistedLength J (w * cs.simple i) := by
  rcases cs.twistedBruhatLE_mul_simple_or_mul_simple_twistedBruhatLE J w i with
    ⟨-, h⟩ | ⟨-, h⟩ <;> rw [IsTwistedRightDescent] <;> omega
theorem isTwistedRightDescent_iff_not_isTwistedRightDescent_mul {J : Set B} {w : W} {i : B} :
    cs.IsTwistedRightDescent J w i ↔ ¬ cs.IsTwistedRightDescent J (w * cs.simple i) i := by
  rw [cs.isTwistedRightDescent_iff, cs.not_isTwistedRightDescent_iff,
    cs.simple_mul_simple_cancel_right]
theorem isTwistedRightDescent_iff_twistedBruhatLE {J : Set B} {w : W} {i : B} :
    cs.IsTwistedRightDescent J w i ↔ cs.TwistedBruhatLE J (w * cs.simple i) w := by
  rcases cs.twistedBruhatLE_mul_simple_or_mul_simple_twistedBruhatLE J w i with
    ⟨hle, hlen⟩ | ⟨_, hlen⟩
  · exact ⟨fun _ ↦ hle, fun _ ↦ cs.isTwistedRightDescent_iff.mpr hlen⟩
  · exact ⟨fun h ↦ absurd (cs.isTwistedRightDescent_iff.mp h) (by omega),
      fun h' ↦ by have := h'.twistedLength_le; omega⟩
theorem not_isTwistedRightDescent_iff_twistedBruhatLE {J : Set B} {w : W} {i : B} :
    ¬ cs.IsTwistedRightDescent J w i ↔ cs.TwistedBruhatLE J w (w * cs.simple i) := by
  rw [cs.isTwistedRightDescent_iff_not_isTwistedRightDescent_mul, not_not,
    cs.isTwistedRightDescent_iff_twistedBruhatLE, cs.simple_mul_simple_cancel_right]

private lemma mul_simple_mul_simple_of_isRightDescent {a b : W} (h : cs.BruhatLE a b) {i : B}
    (ha : cs.IsRightDescent a i) : cs.BruhatLE (a * cs.simple i) (b * cs.simple i) := by
  simpa only [mul_inv_rev, cs.inv_simple, inv_inv] using
    (h.inv.simple_mul_simple_mul_of_isLeftDescent (cs.isLeftDescent_inv_iff.mpr ha)).inv

private lemma twisted_mul_simple_aux {J : Set B} {v w : W} {i : B}
    (h : cs.TwistedBruhatLE J v w) :
    (cs.IsTwistedRightDescent J w i → cs.TwistedBruhatLE J (v * cs.simple i) w) ∧
      (¬ cs.IsTwistedRightDescent J w i →
        cs.TwistedBruhatLE J (v * cs.simple i) (w * cs.simple i)) := by
  obtain ⟨u, hu, hJ, hR⟩ := h
  have hv_shift : ∃ u₁ ∈ cs.parabolic J,
      cs.leftParabolicPart J (v * cs.simple i) * u₁⁻¹ = cs.leftParabolicPart J v * u⁻¹ ∧
        u₁ * cs.minimalRightCosetRep J (v * cs.simple i) =
          (u * cs.minimalRightCosetRep J v) * cs.simple i := by
    rcases mul_simple_decomp_cases cs J v i with ⟨-, hvJ, hvR, -⟩ | ⟨j, hj, heq, hvJ, hvR, -⟩
    · exact ⟨u, hu, by rw [hvJ], by rw [hvR, mul_assoc]⟩
    · exact ⟨u * cs.simple j, mul_mem hu (cs.simple_mem_parabolic hj), by
        rw [hvJ, mul_inv_rev, cs.inv_simple, ← mul_assoc, mul_assoc (cs.leftParabolicPart J v),
          cs.simple_mul_simple_self, mul_one], by rw [hvR, mul_assoc, ← heq, ← mul_assoc]⟩
  obtain ⟨u₁, hu₁, hJ₁_eq, hR₁_eq⟩ := hv_shift
  rcases mul_simple_decomp_cases cs J w i with
    ⟨-, hwJ, hwR, hdw_iff⟩ | ⟨k, hk, hweq, hwJ, hwR, hwk_iff⟩
  · exact ⟨fun hdesc ↦ ⟨u₁, hu₁, hJ₁_eq.symm ▸ hJ,
        hR₁_eq.symm ▸ hR.mul_simple_of_isRightDescent i (hdw_iff.mp hdesc)⟩,
      fun hasc ↦ ⟨u₁, hu₁, hwJ.symm ▸ hJ₁_eq.symm ▸ hJ,
        hwR.symm ▸ hR₁_eq.symm ▸ hR.mul_simple_of_not_isRightDescent i (hdw_iff.not.mp hasc)⟩⟩
  · have hnot_rd : ¬ cs.IsRightDescent (cs.minimalRightCosetRep J w) i := by
      rw [cs.not_isRightDescent_iff, hweq]
      exact cs.not_isLeftDescent_iff.mp (cs.not_isLeftDescent_minimalRightCosetRep J w k hk)
    have hR_step : cs.BruhatLE (u₁ * cs.minimalRightCosetRep J (v * cs.simple i))
        (cs.simple k * cs.minimalRightCosetRep J w) := by
      rw [hR₁_eq, ← hweq]; exact hR.mul_simple_of_not_isRightDescent i hnot_rd
    constructor
    · intro hdesc
      by_cases hle : cs.BruhatLE (u₁ * cs.minimalRightCosetRep J (v * cs.simple i))
          (cs.minimalRightCosetRep J w)
      · exact ⟨u₁, hu₁, hJ₁_eq.symm ▸ hJ, hle⟩
      · exact ⟨cs.simple k * u₁, mul_mem (cs.simple_mem_parabolic hk) hu₁,
          by rw [mul_inv_rev, cs.inv_simple, ← mul_assoc, hJ₁_eq]
             exact hJ.bruhatLE_mul_simple (hwk_iff.mp hdesc),
          by rw [mul_assoc]; exact bruhatLE_simple_mul_of_not_bruhatLE cs hR_step hle⟩
    · intro hasc; have hwk := not_not.mp (hwk_iff.not.mp hasc)
      by_cases hle : cs.BruhatLE (u₁ * cs.minimalRightCosetRep J (v * cs.simple i))
          (cs.minimalRightCosetRep J w)
      · exact ⟨u₁, hu₁, by
          rw [hwJ, hJ₁_eq]
          exact (cs.bruhatStep_mul_simple_of_isRightDescent k hwk).bruhatLE.trans hJ,
          hwR.symm ▸ hle⟩
      · exact ⟨cs.simple k * u₁, mul_mem (cs.simple_mem_parabolic hk) hu₁,
          by rw [hwJ, mul_inv_rev, cs.inv_simple, ← mul_assoc, hJ₁_eq]
             exact mul_simple_mul_simple_of_isRightDescent cs hJ hwk,
          by rw [hwR, mul_assoc]; exact bruhatLE_simple_mul_of_not_bruhatLE cs hR_step hle⟩

private lemma reduce_right_simple_aux {J : Set B} {v u₀ c t : W} {i : B}
    (hv : ¬ cs.IsTwistedRightDescent J v i) (hu₀ : u₀ ∈ cs.parabolic J)
    (hc : cs.BruhatLE c (cs.leftParabolicPart J v * u₀⁻¹))
    (hRu₀ : cs.BruhatLE (u₀ * cs.minimalRightCosetRep J v) (t * cs.simple i)) :
    ∃ u' ∈ cs.parabolic J,
      cs.BruhatLE c (cs.leftParabolicPart J v * u'⁻¹) ∧
        cs.BruhatLE (u' * cs.minimalRightCosetRep J v) t := by
  have hv_min := cs.not_isLeftDescent_minimalRightCosetRep J v
  rcases mul_simple_decomp_cases cs J v i with ⟨hvmin, -, -, hdv_iff⟩ | ⟨j, hj, hveq, -, -, hvj_iff⟩
  · have hnot_uv : ¬ cs.IsRightDescent (u₀ * cs.minimalRightCosetRep J v) i := by
      rw [cs.not_isRightDescent_iff, mul_assoc,
        cs.length_mul_of_forall_not_isLeftDescent hu₀ hvmin,
        cs.length_mul_of_forall_not_isLeftDescent hu₀ hv_min,
        cs.not_isRightDescent_iff.mp (hdv_iff.not.mp hv), add_assoc]
    exact ⟨u₀, hu₀, hc, by
      simpa only [cs.simple_mul_simple_cancel_right] using hRu₀.bruhatLE_mul_simple hnot_uv⟩
  · have hvj := not_not.mp (hvj_iff.not.mp hv)
    have hu₀j_mem := mul_mem hu₀ (cs.simple_mem_parabolic hj)
    by_cases huj : cs.IsRightDescent u₀ j
    · have hnot_u : ¬ cs.IsRightDescent ((u₀ * cs.simple j) * cs.minimalRightCosetRep J v) i := by
        rw [cs.not_isRightDescent_iff, mul_assoc, hveq, ← mul_assoc,
          cs.simple_mul_simple_cancel_right, cs.length_mul_of_forall_not_isLeftDescent hu₀ hv_min,
          cs.length_mul_of_forall_not_isLeftDescent hu₀j_mem hv_min]
        have := cs.isRightDescent_iff.mp huj; omega
      have hRu_j : cs.BruhatLE ((u₀ * cs.simple j) * cs.minimalRightCosetRep J v) t := by
        simpa only [cs.simple_mul_simple_cancel_right] using
          ((mul_minimalRightCosetRep_mono cs hu₀j_mem hu₀ hv_min
            (cs.bruhatStep_mul_simple_of_isRightDescent j huj).bruhatLE).trans
            hRu₀).bruhatLE_mul_simple hnot_u
      have hv'_le : cs.BruhatLE (cs.leftParabolicPart J v * cs.simple j)
          (cs.leftParabolicPart J v * 1) := by
        rw [mul_one]; exact (cs.bruhatStep_mul_simple_of_isRightDescent j hvj).bruhatLE
      obtain ⟨r, hr, hcr⟩ := cs.exists_bruhatLE_demazureMul_of_bruhatLE_mul (c := c)
        (q := cs.simple j * u₀⁻¹) hv'_le
        (by simpa only [mul_assoc, cs.simple_mul_simple_cancel_left] using hc)
      rw [cs.one_demazureMul] at hr
      have hr_inv : cs.BruhatLE r⁻¹ (u₀ * cs.simple j) := by
        simpa only [mul_inv_rev, cs.inv_simple, inv_inv] using hr.inv
      have hr_mem : r⁻¹ ∈ cs.parabolic J := cs.mem_parabolic_of_bruhatLE hu₀j_mem hr_inv
      exact ⟨r⁻¹, hr_mem, by rwa [inv_inv],
        (mul_minimalRightCosetRep_mono cs hr_mem hu₀j_mem hv_min hr_inv).trans hRu_j⟩
    · have hnot_uv : ¬ cs.IsRightDescent (u₀ * cs.minimalRightCosetRep J v) i := by
        rw [cs.not_isRightDescent_iff, mul_assoc, hveq, ← mul_assoc,
          cs.length_mul_of_forall_not_isLeftDescent hu₀j_mem hv_min,
          cs.length_mul_of_forall_not_isLeftDescent hu₀ hv_min,
          cs.not_isRightDescent_iff.mp huj]; omega
      exact ⟨u₀, hu₀, hc, by
        simpa only [cs.simple_mul_simple_cancel_right] using hRu₀.bruhatLE_mul_simple hnot_uv⟩

section RightLiftingDot
variable {cs}

/-- **Right lifting property (upper descent form)**: `v ≤_J w` and `w * sᵢ <_J w` imply
`v * sᵢ ≤_J w`. -/
theorem TwistedBruhatLE.mul_simple_of_isTwistedRightDescent {J : Set B} {v w : W} {i : B}
    (h : cs.TwistedBruhatLE J v w) (hw : cs.IsTwistedRightDescent J w i) :
    cs.TwistedBruhatLE J (v * cs.simple i) w := (twisted_mul_simple_aux cs h).1 hw

/-- **Right lifting property (upper ascent form)**: `v ≤_J w` and `w <_J w * sᵢ` imply
`v * sᵢ ≤_J w * sᵢ`. -/
theorem TwistedBruhatLE.mul_simple_of_not_isTwistedRightDescent {J : Set B} {v w : W} {i : B}
    (h : cs.TwistedBruhatLE J v w) (hw : ¬ cs.IsTwistedRightDescent J w i) :
    cs.TwistedBruhatLE J (v * cs.simple i) (w * cs.simple i) := (twisted_mul_simple_aux cs h).2 hw

/-- **Right lifting property (lower ascent form)**: `v ≤_J w` and `v <_J v * sᵢ` imply
`v ≤_J w * sᵢ`. -/
theorem TwistedBruhatLE.twistedBruhatLE_mul_simple {J : Set B} {v w : W} {i : B}
    (h : cs.TwistedBruhatLE J v w) (hv : ¬ cs.IsTwistedRightDescent J v i) :
    cs.TwistedBruhatLE J v (w * cs.simple i) := by
  by_cases hw : cs.IsTwistedRightDescent J w i
  swap; · exact h.trans (cs.not_isTwistedRightDescent_iff_twistedBruhatLE.mp hw)
  obtain ⟨u, hu, hJ, hR⟩ := h
  rcases mul_simple_decomp_cases cs J w i with ⟨-, hwJ, hwR, -⟩ | ⟨k, hk, hweq, hwJ, hwR, -⟩
  · obtain ⟨u', hu', hJ', hR''⟩ := reduce_right_simple_aux cs
      (t := cs.minimalRightCosetRep J (w * cs.simple i)) hv hu hJ
      (by rwa [hwR, cs.simple_mul_simple_cancel_right])
    exact ⟨u', hu', hwJ.symm ▸ hJ', hR''⟩
  · by_cases hvu : cs.IsRightDescent (cs.leftParabolicPart J v * u⁻¹) k
    · exact ⟨u, hu, hwJ.symm ▸ hJ.mul_simple_of_isRightDescent k hvu, hwR.symm ▸ hR⟩
    · obtain ⟨u', hu', hJ', hR'⟩ := reduce_right_simple_aux cs
        (c := cs.leftParabolicPart J w * cs.simple k) (t := cs.minimalRightCosetRep J w)
        hv (mul_mem (cs.simple_mem_parabolic hk) hu)
        (by rw [mul_inv_rev, cs.inv_simple, ← mul_assoc]
            exact hJ.mul_simple_of_not_isRightDescent k hvu)
        (by rw [mul_assoc, hweq]; exact hR.simple_mul_of_not_isLeftDescent k
              (cs.not_isLeftDescent_minimalRightCosetRep J w k hk))
      exact ⟨u', hu', hwJ.symm ▸ hJ', hwR.symm ▸ hR'⟩

/-- **Right lifting property (lower descent form)**: `v ≤_J w` and `v * sᵢ <_J v` imply
`v * sᵢ ≤_J w * sᵢ`. -/
theorem TwistedBruhatLE.mul_simple_mul_simple_of_isTwistedRightDescent {J : Set B} {v w : W}
    {i : B} (h : cs.TwistedBruhatLE J v w) (hv : cs.IsTwistedRightDescent J v i) :
    cs.TwistedBruhatLE J (v * cs.simple i) (w * cs.simple i) := by
  by_cases hw : cs.IsTwistedRightDescent J w i
  · exact (h.mul_simple_of_isTwistedRightDescent hw).twistedBruhatLE_mul_simple
      (cs.isTwistedRightDescent_iff_not_isTwistedRightDescent_mul.mp hv)
  · exact h.mul_simple_of_not_isTwistedRightDescent hw

end RightLiftingDot

/-! #### Covering relations, Dyer's chain property, and gradedness of $(W, \le_J)$ -/

/-- `w` **covers** `v` in the $J$-twisted Bruhat order `(W, ≤_J)`. -/
def TwistedBruhatCovBy (J : Set B) (v w : W) : Prop :=
  @CovBy W (cs.twistedBruhatPartialOrder J).toLT v w
theorem twistedBruhatCovBy_def (J : Set B) (v w : W) :
    cs.TwistedBruhatCovBy J v w = @CovBy W (cs.twistedBruhatPartialOrder J).toLT v w := (rfl)

private lemma exists_bruhatLE_length_add_one {x y : W} (h : cs.BruhatLE x y) (hne : x ≠ y) :
    ∃ z : W, cs.BruhatLE x z ∧ cs.BruhatLE z y ∧ cs.length z = cs.length x + 1 := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length y = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing y with
  | _ n ih =>
    obtain ⟨z₁, hxz₁, hz₁y, hlen⟩ := h.exists_bruhatStep_of_ne hne
    rcases eq_or_ne x z₁ with rfl | hne₁
    · exact ⟨y, h, cs.bruhatLE_refl y, hlen.symm⟩
    · obtain ⟨z, hxz, hzz₁, hzlen⟩ := ih (cs.length z₁) (by omega) hxz₁ hne₁ rfl
      exact ⟨z, hxz, hzz₁.trans hz₁y.bruhatLE, hzlen⟩

variable {cs} in
/-- **Dyer's chain property for `(W, ≤_J)`**: whenever `v <_J w`, there exists `z` with
`v ≤_J z ≤_J w` and `ʲℓ(z) + 1 = ʲℓ(w)`. -/
theorem TwistedBruhatLE.exists_twistedBruhatLE_length_add_one {J : Set B} {v w : W}
    (h : cs.TwistedBruhatLE J v w) (hne : v ≠ w) :
    ∃ z : W, cs.TwistedBruhatLE J v z ∧ cs.TwistedBruhatLE J z w ∧
      cs.twistedLength J z + 1 = cs.twistedLength J w := by
  obtain ⟨n, hn⟩ : ∃ n, cs.length (cs.minimalRightCosetRep J w) = n := ⟨_, rfl⟩
  induction n generalizing v w with
  | zero =>
    have hwR : cs.minimalRightCosetRep J w = 1 := cs.length_eq_zero_iff.mp hn
    have hvR := cs.bruhatLE_one_iff.mp (hwR ▸ h.minimalRightCosetRep)
    have hmem_of : ∀ x, cs.minimalRightCosetRep J x = 1 → x ∈ cs.parabolic J := fun x hx ↦ by
      have := cs.leftParabolicPart_mul_minimalRightCosetRep J x
      rw [hx, mul_one] at this; exact this ▸ cs.leftParabolicPart_mem J x
    have hw_mem := hmem_of w hwR; have hv_mem := hmem_of v hvR
    obtain ⟨z, hwz, hzv, hzlen⟩ := exists_bruhatLE_length_add_one cs
      ((cs.twistedBruhatLE_iff_of_mem_parabolic hv_mem hw_mem).mp h) hne.symm
    have hz_mem : z ∈ cs.parabolic J := cs.mem_parabolic_of_bruhatLE hv_mem hzv
    refine ⟨z, (cs.twistedBruhatLE_iff_of_mem_parabolic hv_mem hz_mem).mpr hzv,
      (cs.twistedBruhatLE_iff_of_mem_parabolic hz_mem hw_mem).mpr hwz, ?_⟩
    rw [cs.twistedLength_of_mem_parabolic hz_mem, cs.twistedLength_of_mem_parabolic hw_mem]; omega
  | succ n ih =>
    obtain ⟨i, hi⟩ := cs.exists_rightDescent_of_ne_one (w := cs.minimalRightCosetRep J w)
      (fun h1 ↦ by rw [h1, cs.length_one] at hn; omega)
    have hmin_si := cs.not_isLeftDescent_mul_simple_of_isRightDescent
      (cs.not_isLeftDescent_minimalRightCosetRep J w) hi
    have hw_eq : w * cs.simple i =
        cs.leftParabolicPart J w * (cs.minimalRightCosetRep J w * cs.simple i) := by
      rw [← mul_assoc, cs.leftParabolicPart_mul_minimalRightCosetRep]
    have hwsi_J := hw_eq ▸ cs.leftParabolicPart_mul_of_not_isLeftDescent
      (cs.leftParabolicPart_mem J w) hmin_si
    have hwsi_R := hw_eq ▸ cs.minimalRightCosetRep_mul_of_not_isLeftDescent
      (cs.leftParabolicPart_mem J w) hmin_si
    have hwsi_len : cs.length (cs.minimalRightCosetRep J (w * cs.simple i)) = n := by
      rw [hwsi_R]; have := cs.isRightDescent_iff.mp hi; omega
    have hwsi_tlen : cs.twistedLength J (w * cs.simple i) + 1 = cs.twistedLength J w := by
      rw [twistedLength, twistedLength, hwsi_J, hwsi_R]; have := cs.isRightDescent_iff.mp hi; omega
    have hw_desc := cs.isTwistedRightDescent_iff.mpr hwsi_tlen
    have hwsi_le := cs.isTwistedRightDescent_iff_twistedBruhatLE.mp hw_desc
    by_cases hv_desc : cs.IsTwistedRightDescent J v i
    · obtain ⟨z', hvz', hz'w, hz'len⟩ :=
        ih (h.mul_simple_mul_simple_of_isTwistedRightDescent hv_desc)
          (fun heq ↦ hne (mul_right_cancel heq)) hwsi_len
      by_cases hz'_desc : cs.IsTwistedRightDescent J z' i
      · have hv_z' : cs.TwistedBruhatLE J v z' := by
          simpa only [cs.simple_mul_simple_cancel_right] using
            hvz'.mul_simple_of_isTwistedRightDescent hz'_desc
        exact ⟨w * cs.simple i, hv_z'.trans hz'w, hwsi_le, hwsi_tlen⟩
      · have := cs.not_isTwistedRightDescent_iff.mp hz'_desc
        exact ⟨z' * cs.simple i,
          by simpa only [cs.simple_mul_simple_cancel_right] using
            hvz'.mul_simple_of_not_isTwistedRightDescent hz'_desc,
          by simpa only [cs.simple_mul_simple_cancel_right] using
            hz'w.mul_simple_of_not_isTwistedRightDescent
              (cs.isTwistedRightDescent_iff_not_isTwistedRightDescent_mul.mp hw_desc), by omega⟩
    · exact ⟨w * cs.simple i, h.twistedBruhatLE_mul_simple hv_desc, hwsi_le, hwsi_tlen⟩

/-- **Covering characterization for `(W, ≤_J)`**: `w` covers `v` in `(W, ≤_J)` if and only if
`v ≤_J w` and `ʲℓ(v) + 1 = ʲℓ(w)`. -/
@[simp, grind =] theorem twistedBruhatCovBy_iff {J : Set B} {v w : W} :
    cs.TwistedBruhatCovBy J v w ↔
      cs.TwistedBruhatLE J v w ∧ cs.twistedLength J v + 1 = cs.twistedLength J w := by
  let _ : PartialOrder W := cs.twistedBruhatPartialOrder J
  constructor
  · rintro ⟨hlt, hcov⟩; rw [cs.twistedBruhatPartialOrder_lt] at hlt
    obtain ⟨z, hvz, hzw, hzlen⟩ := hlt.1.exists_twistedBruhatLE_length_add_one hlt.2
    rcases eq_or_ne v z with rfl | hne
    · exact ⟨hlt.1, hzlen⟩
    · exact absurd (hcov ((cs.twistedBruhatPartialOrder_lt J).mpr ⟨hvz, hne⟩)
        ((cs.twistedBruhatPartialOrder_lt J).mpr ⟨hzw, by rintro rfl; omega⟩)) id
  · rintro ⟨hle, hlen⟩
    refine ⟨(cs.twistedBruhatPartialOrder_lt J).mpr ⟨hle, by rintro rfl; omega⟩, fun z hvz hzw ↦ ?_⟩
    rw [cs.twistedBruhatPartialOrder_lt] at hvz hzw
    have := hvz.1.twistedLength_lt_of_ne hvz.2; have := hzw.1.twistedLength_lt_of_ne hzw.2; omega

/-- A **saturated ascending chain** `x₀ ⋖_J x₁ ⋖_J ⋯ ⋖_J x_k` in `(W, ≤_J)`. -/
abbrev TwistedBruhatChain (J : Set B) : Type _ :=
  RelSeries {p : W × W | cs.TwistedBruhatCovBy J p.1 p.2}

/-- **Gradedness of `(W, ≤_J)`**: every saturated chain `C` satisfies
`ʲℓ(C.head) + C.length = ʲℓ(C.last)`. -/
theorem TwistedBruhatChain.twistedLength_head_add_length {cs : CoxeterSystem M W} {J : Set B}
    (C : cs.TwistedBruhatChain J) :
    cs.twistedLength J C.head + (C.length : ℤ) = cs.twistedLength J C.last := by
  induction C using RelSeries.inductionOn with
  | singleton x => simp
  | cons C x hx ih =>
    have hcov : cs.twistedLength J x + 1 = cs.twistedLength J C.head :=
      (cs.twistedBruhatCovBy_iff.mp hx).2
    simp only [RelSeries.head_cons, RelSeries.last_cons, RelSeries.cons_length, Nat.cast_add,
      Nat.cast_one]; omega

/-- **Existence of saturated chains in `(W, ≤_J)`**: whenever `v ≤_J w`, there exists a saturated
chain from `v` to `w`. -/
theorem exists_twistedBruhatChain {J : Set B} {v w : W} (h : cs.TwistedBruhatLE J v w) :
    ∃ C : cs.TwistedBruhatChain J, C.head = v ∧ C.last = w := by
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = cs.twistedLength J w - cs.twistedLength J v :=
    ⟨(cs.twistedLength J w - cs.twistedLength J v).toNat,
      Int.toNat_of_nonneg (sub_nonneg.mpr h.twistedLength_le)⟩
  induction d generalizing w with
  | zero =>
    obtain rfl : v = w := by by_contra hne; have := h.twistedLength_lt_of_ne hne; omega
    exact ⟨RelSeries.singleton _ v, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨z, hvz, hzw, hzlen⟩ := h.exists_twistedBruhatLE_length_add_one (by rintro rfl; omega)
    obtain ⟨C, hhead, hlast⟩ := ih hvz (by omega)
    exact ⟨C.snoc w (hlast ▸ cs.twistedBruhatCovBy_iff.mpr ⟨hzw, hzlen⟩),
      by rw [RelSeries.head_snoc, hhead], RelSeries.last_snoc _ _ _⟩

end IntervalAndLifting

/-! ### Bundled posets $(W, \le_J)$, ${}^J Q$, and ${}^J \hat{Q}$ -/

section BundledPosets

variable {B W : Type*} [Group W] {M : CoxeterMatrix B}

/-- Bundled type wrapper equipping `W` with the $J$-twisted Bruhat partial order `≤_J`. -/
structure TwistedBruhatPoset (cs : CoxeterSystem M W) (J : Set B) where
  /-- The underlying Coxeter group element. -/
  elem : W

namespace TwistedBruhatPoset

variable {cs : CoxeterSystem M W} {J : Set B}

@[ext (iff := false)]
theorem ext {x y : cs.TwistedBruhatPoset J} (h : x.elem = y.elem) : x = y := by
  cases x; cases y; congr
theorem ext_iff {x y : cs.TwistedBruhatPoset J} : x = y ↔ x.elem = y.elem := ⟨congrArg elem, ext⟩

/-- Canonical bijection between `cs.TwistedBruhatPoset J` and `W`. -/
def equiv : cs.TwistedBruhatPoset J ≃ W := ⟨elem, mk, fun _ ↦ rfl, fun _ ↦ rfl⟩
@[simp] theorem equiv_apply (a : cs.TwistedBruhatPoset J) : equiv a = a.elem := (rfl)
@[simp] theorem equiv_symm_apply (w : W) : (equiv (cs := cs) (J := J)).symm w = ⟨w⟩ := (rfl)

/-- Partial order instance on `cs.TwistedBruhatPoset J` given by `cs.TwistedBruhatLE J`. -/
instance instPartialOrder : PartialOrder (cs.TwistedBruhatPoset J) where
  le a b := cs.TwistedBruhatLE J a.elem b.elem
  le_refl a := cs.twistedBruhatLE_refl J a.elem
  le_trans _ _ _ := TwistedBruhatLE.trans
  le_antisymm _ _ h₁ h₂ := ext (h₁.antisymm h₂)
@[simp, grind =] theorem le_iff {a b : cs.TwistedBruhatPoset J} :
    a ≤ b ↔ cs.TwistedBruhatLE J a.elem b.elem := Iff.rfl
@[simp, grind =] theorem lt_iff {a b : cs.TwistedBruhatPoset J} :
    a < b ↔ cs.TwistedBruhatLE J a.elem b.elem ∧ a.elem ≠ b.elem := by
  rw [lt_iff_le_and_ne, le_iff, ne_eq, ext_iff]

/-- Finite closed interval `[a, b]` inside `cs.TwistedBruhatPoset J`. -/
noncomputable def iccFinset (a b : cs.TwistedBruhatPoset J) : Finset (cs.TwistedBruhatPoset J) :=
  (cs.finite_twistedBruhatInterval J a.elem b.elem).toFinset.map
    ⟨mk, fun _ _ heq ↦ congrArg elem heq⟩
theorem mem_iccFinset {a b x : cs.TwistedBruhatPoset J} : x ∈ iccFinset a b ↔ a ≤ x ∧ x ≤ b := by
  simp only [iccFinset, Finset.mem_map, Set.Finite.mem_toFinset, mem_twistedBruhatInterval, le_iff]
  exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx ↦ ⟨x.elem, hx, rfl⟩⟩

/-- Unconditional local finiteness of `cs.TwistedBruhatPoset J`. -/
noncomputable instance instLocallyFiniteOrder : LocallyFiniteOrder (cs.TwistedBruhatPoset J) :=
  @LocallyFiniteOrder.ofIcc _ _ (Classical.decEq _) iccFinset (fun _ _ _ ↦ mem_iccFinset)

/-- Covering relation in `cs.TwistedBruhatPoset J` matches `cs.TwistedBruhatCovBy J`. -/
theorem covBy_iff {a b : cs.TwistedBruhatPoset J} :
    a ⋖ b ↔ cs.TwistedBruhatLE J a.elem b.elem ∧
      cs.twistedLength J a.elem + 1 = cs.twistedLength J b.elem := by
  rw [← cs.twistedBruhatCovBy_iff, cs.twistedBruhatCovBy_def]
  let _ : PartialOrder W := cs.twistedBruhatPartialOrder J
  have hlt : ∀ x y : cs.TwistedBruhatPoset J, x < y ↔ x.elem < y.elem :=
    fun _ _ ↦ lt_iff.trans (cs.twistedBruhatPartialOrder_lt J).symm
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(hlt a b).mp h1,
      fun c h1c h2c ↦ h2 ((hlt a ⟨c⟩).mpr h1c) ((hlt ⟨c⟩ b).mpr h2c)⟩,
    fun ⟨h1, h2⟩ ↦ ⟨(hlt a b).mpr h1, fun c h1c h2c ↦ h2 ((hlt a c).mp h1c) ((hlt c b).mp h2c)⟩⟩

end TwistedBruhatPoset

/-- The **Bao–He interval poset** `ʲQ = {(v, w) ∈ W × W | v ≤_J w}`, ordered by interval
containment `(v', w') ≼_J (v, w) ↔ v ≤_J v' ∧ w' ≤_J w`. -/
structure TwistedBruhatIntervalPoset (cs : CoxeterSystem M W) (J : Set B) where
  /-- Lower endpoint `v` of the $J$-Bruhat pair `(v, w)`. -/
  lower : W
  /-- Upper endpoint `w` of the $J$-Bruhat pair `(v, w)`. -/
  upper : W
  /-- Proof that `v ≤_J w`. -/
  le_twisted : cs.TwistedBruhatLE J lower upper

namespace TwistedBruhatIntervalPoset

variable {cs : CoxeterSystem M W} {J : Set B}

@[ext (iff := false)] theorem ext {p q : cs.TwistedBruhatIntervalPoset J}
    (h₁ : p.lower = q.lower) (h₂ : p.upper = q.upper) : p = q := by
  cases p; cases q; simp only [mk.injEq]; exact ⟨h₁, h₂⟩
theorem ext_iff {p q : cs.TwistedBruhatIntervalPoset J} :
    p = q ↔ p.lower = q.lower ∧ p.upper = q.upper :=
  ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h₁, h₂⟩ ↦ ext h₁ h₂⟩

/-- Partial order instance on `ʲQ`: `(v', w') ≼_J (v, w) ↔ v ≤_J v' ∧ w' ≤_J w`. -/
instance instPartialOrder : PartialOrder (cs.TwistedBruhatIntervalPoset J) where
  le p q := cs.TwistedBruhatLE J q.lower p.lower ∧ cs.TwistedBruhatLE J p.upper q.upper
  le_refl p := ⟨cs.twistedBruhatLE_refl J p.lower, cs.twistedBruhatLE_refl J p.upper⟩
  le_trans _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₁.2.trans h₂.2⟩
  le_antisymm _ _ h₁ h₂ := ext (h₂.1.antisymm h₁.1) (h₁.2.antisymm h₂.2)
@[simp, grind =] theorem le_iff {p q : cs.TwistedBruhatIntervalPoset J} :
    p ≤ q ↔ cs.TwistedBruhatLE J q.lower p.lower ∧ cs.TwistedBruhatLE J p.upper q.upper := Iff.rfl

/-- Rank function `rank (v, w) = (ʲℓ(w) - ʲℓ(v)).toNat` on `ʲQ`. -/
noncomputable def rank (p : cs.TwistedBruhatIntervalPoset J) : ℕ :=
  (cs.twistedLength J p.upper - cs.twistedLength J p.lower).toNat
theorem rank_def (p : cs.TwistedBruhatIntervalPoset J) :
    p.rank = (cs.twistedLength J p.upper - cs.twistedLength J p.lower).toNat := (rfl)
theorem coe_rank (p : cs.TwistedBruhatIntervalPoset J) :
    (p.rank : ℤ) = cs.twistedLength J p.upper - cs.twistedLength J p.lower :=
  Int.toNat_of_nonneg (sub_nonneg.mpr p.le_twisted.twistedLength_le)
theorem rank_eq_zero_iff (p : cs.TwistedBruhatIntervalPoset J) :
    p.rank = 0 ↔ p.lower = p.upper := by
  refine ⟨fun h ↦ ?_, fun h ↦ by have := p.coe_rank; rw [h, sub_self] at this; omega⟩
  by_contra hne; have := p.le_twisted.twistedLength_lt_of_ne hne; have := p.coe_rank; omega
theorem rank_lt_of_lt {p q : cs.TwistedBruhatIntervalPoset J} (h : p < q) : p.rank < q.rank := by
  obtain ⟨hle, hne⟩ := lt_iff_le_and_ne.mp h
  have := hle.1.twistedLength_le; have := hle.2.twistedLength_le
  have := p.coe_rank; have := q.coe_rank
  by_cases hl : q.lower = p.lower
  · have := hle.2.twistedLength_lt_of_ne (fun hu ↦ hne (ext hl.symm hu)); omega
  · have := hle.1.twistedLength_lt_of_ne hl; omega

/-- Unconditional finiteness of closed intervals `[p, q]` in `ʲQ`. -/
theorem finite_Icc (p q : cs.TwistedBruhatIntervalPoset J) : (Set.Icc p q).Finite := by
  have hfin := (cs.finite_twistedBruhatInterval J q.lower q.upper).prod
    (cs.finite_twistedBruhatInterval J q.lower q.upper)
  refine (hfin.preimage (f := fun r : cs.TwistedBruhatIntervalPoset J ↦ (r.lower, r.upper))
    fun _ _ _ _ hxy ↦ ext (congrArg Prod.fst hxy) (congrArg Prod.snd hxy)).subset
      fun r ⟨_, hrq⟩ ↦ ⟨⟨hrq.1, r.le_twisted.trans hrq.2⟩, ⟨hrq.1.trans r.le_twisted, hrq.2⟩⟩

/-- Unconditional local finiteness of `ʲQ = cs.TwistedBruhatIntervalPoset J`. -/
noncomputable instance instLocallyFiniteOrder :
    LocallyFiniteOrder (cs.TwistedBruhatIntervalPoset J) :=
  @LocallyFiniteOrder.ofIcc _ _ (Classical.decEq _)
    (fun p q ↦ (finite_Icc p q).toFinset) (fun _ _ _ ↦ Set.Finite.mem_toFinset _)

/-- **Covering characterization in `ʲQ`**: `p ⋖ q` iff `p ≤ q` and `p.rank + 1 = q.rank`. -/
theorem covBy_iff {p q : cs.TwistedBruhatIntervalPoset J} :
    p ⋖ q ↔ p ≤ q ∧ p.rank + 1 = q.rank := by
  constructor
  · rintro ⟨hlt, hcov⟩; refine ⟨hlt.le, le_antisymm (rank_lt_of_lt hlt) ?_⟩
    by_contra hgt; push Not at hgt; have hp := p.coe_rank; have hq := q.coe_rank
    by_cases hl : q.lower = p.lower
    · obtain ⟨z, hpz, hzq, hzlen⟩ := hlt.le.2.exists_twistedBruhatLE_length_add_one
        (fun hu ↦ hlt.ne (ext hl.symm hu))
      let r : cs.TwistedBruhatIntervalPoset J := ⟨q.lower, z, hl ▸ p.le_twisted.trans hpz⟩
      exact hcov (c := r)
        (lt_of_le_of_ne ⟨hl ▸ cs.twistedBruhatLE_refl J _, hpz⟩ fun h ↦ by
          have hzu : p.upper = z := congrArg upper h; rw [← hzu] at hzlen; rw [hl] at hq; omega)
        (lt_of_le_of_ne ⟨cs.twistedBruhatLE_refl J _, hzq⟩ fun h ↦ by
          have hzu : z = q.upper := congrArg upper h; rw [hzu] at hzlen; omega)
    · obtain ⟨z, hqz, hzp, hzlen⟩ := hlt.le.1.exists_twistedBruhatLE_length_add_one hl
      let r : cs.TwistedBruhatIntervalPoset J := ⟨z, p.upper, hzp.trans p.le_twisted⟩
      exact hcov (c := r)
        (lt_of_le_of_ne ⟨hzp, cs.twistedBruhatLE_refl J _⟩ fun h ↦ by
          have hzl : p.lower = z := congrArg lower h; rw [← hzl] at hzlen; omega)
        (lt_of_le_of_ne ⟨hqz, hlt.le.2⟩ fun h ↦ by
          have hzl : z = q.lower := congrArg lower h
          have hzu : r.upper = q.upper := congrArg upper h
          change p.upper = q.upper at hzu
          rw [hzl] at hzlen; rw [hzu] at hp; omega)
  · rintro ⟨hle, hrank⟩
    refine ⟨lt_of_le_of_ne hle (by rintro rfl; omega), fun r hpr hrq ↦ ?_⟩
    have := rank_lt_of_lt hpr; have := rank_lt_of_lt hrq; omega

/-- In `ʲQ̂ = WithBot (cs.TwistedBruhatIntervalPoset J)`, `⊥` is covered precisely by the diagonal
elements `(w, w)` of rank `0`. -/
theorem bot_covBy_coe_iff (p : cs.TwistedBruhatIntervalPoset J) :
    (⊥ : WithBot (cs.TwistedBruhatIntervalPoset J)) ⋖ (p : WithBot _) ↔ p.lower = p.upper := by
  constructor
  · rintro ⟨-, hcov⟩; by_contra hne
    let d : cs.TwistedBruhatIntervalPoset J := ⟨p.lower, p.lower, cs.twistedBruhatLE_refl J _⟩
    exact hcov (WithBot.bot_lt_coe d) (WithBot.coe_lt_coe.mpr
      (lt_of_le_of_ne ⟨cs.twistedBruhatLE_refl J _, p.le_twisted⟩ (fun h ↦ hne (congrArg upper h))))
  · intro heq; refine ⟨WithBot.bot_lt_coe p, fun x hbx hxp ↦ ?_⟩
    cases x with
    | bot => exact lt_irrefl _ hbx
    | coe r =>
      have hlt := rank_lt_of_lt (WithBot.coe_lt_coe.mp hxp)
      rw [(rank_eq_zero_iff p).mpr heq] at hlt; exact Nat.not_lt_zero _ hlt

end TwistedBruhatIntervalPoset

end BundledPosets

/-! ### Concrete `[Nontrivial]` separation witnesses on `Equiv.Perm (Fin 3)` -/

section NonVacuity

private lemma permThree_apply_ne (i : Fin 2) (k : Fin 3)
    (h1 : (k : ℕ) ≠ (TauCeti.BraidGroup.strand (n := 3) i : ℕ))
    (h2 : (k : ℕ) ≠ (TauCeti.BraidGroup.strandSucc (n := 3) i : ℕ)) :
    (TauCeti.permCoxeterSystem 3).simple i k = k := by
  simp only [TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap]
  exact Equiv.swap_apply_of_ne_of_ne (fun h ↦ h1 (congrArg Fin.val h))
    (fun h ↦ h2 (congrArg Fin.val h))

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3` (type `A₂`) and `J = {0}`:
* `Equiv.Perm (Fin 3)` is nontrivial;
* `s₀ <_J 1` while `1 < s₀` in ordinary Bruhat order (`¬ (s₀ ≤ 1)` and `¬ (1 ≤_J s₀)`), with
  strictly negative twisted length `ʲℓ(s₀) = -1 < 0 = ʲℓ(1)`;
* `s₀ ⋖_J 1 ⋖_J s₁` and `¬ (s₀ ⋖_J s₁)`, while `s₀` and `s₁` are Bruhat-incomparable;
* `1 <_J s₀ * s₁ * s₀` holds despite `(s₀ * s₁ * s₀)_J = s₀ ≰ 1 = 1_J`. -/
theorem exists_twistedBruhat_witness_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    let J : Set (Fin 2) := {0}
    let s₀ := cs.simple 0
    let s₁ := cs.simple 1
    let w₀ := s₀ * s₁ * s₀
    Nontrivial (Equiv.Perm (Fin 3)) ∧
    (cs.TwistedBruhatLT J s₀ 1 ∧ ¬ cs.BruhatLE s₀ 1 ∧ ¬ cs.TwistedBruhatLE J 1 s₀ ∧
      cs.twistedLength J s₀ = -1 ∧ cs.twistedLength J 1 = 0) ∧
    (cs.TwistedBruhatCovBy J s₀ 1 ∧ cs.TwistedBruhatCovBy J 1 s₁ ∧
      ¬ cs.TwistedBruhatCovBy J s₀ s₁ ∧ ¬ cs.BruhatLE s₀ s₁ ∧ ¬ cs.BruhatLE s₁ s₀) ∧
    (cs.TwistedBruhatLT J 1 w₀ ∧
      cs.leftParabolicPart J w₀ = s₀ ∧ cs.leftParabolicPart J 1 = 1 ∧
      ¬ cs.BruhatLE (cs.leftParabolicPart J w₀) (cs.leftParabolicPart J 1)) := by
  let cs := TauCeti.permCoxeterSystem 3; let J : Set (Fin 2) := {0}
  let s₀ : Equiv.Perm (Fin 3) := cs.simple 0; let s₁ : Equiv.Perm (Fin 3) := cs.simple 1
  let w₀ : Equiv.Perm (Fin 3) := s₀ * s₁ * s₀
  have hs0_mem : s₀ ∈ cs.parabolic J := cs.simple_mem_parabolic (Set.mem_singleton 0)
  have hnot_ld : ∀ a b : Fin 2, a ≠ b → ¬ cs.IsLeftDescent (cs.simple b) a := fun a b hab hd ↦
    hab <| cs.simple_injective <| (mul_eq_one_iff_eq_inv.mp <| cs.length_eq_zero_iff.mp <| by
      have := cs.isLeftDescent_iff.mp hd; rw [cs.length_simple] at this; omega).trans
      (cs.inv_simple b)
  have hs1_not_desc : ∀ j ∈ J, ¬ cs.IsLeftDescent s₁ j := fun j hj ↦
    Set.mem_singleton_iff.mp hj ▸ hnot_ld 0 1 (by decide)
  have hs0_lt_1 : cs.TwistedBruhatLT J s₀ 1 :=
    ⟨(cs.twistedBruhatLE_iff_of_mem_parabolic hs0_mem (one_mem _)).mpr (cs.one_bruhatLE s₀),
      cs.simple_ne_one 0⟩
  have hnot_s0_le_1 : ¬ cs.BruhatLE s₀ 1 := fun h ↦ cs.simple_ne_one 0 (cs.bruhatLE_one_iff.mp h)
  have htlen_s0 : cs.twistedLength J s₀ = -1 := by
    rw [cs.twistedLength_of_mem_parabolic hs0_mem, cs.length_simple]; rfl
  have htlen_s1 : cs.twistedLength J s₁ = 1 := by
    rw [cs.twistedLength_of_not_isLeftDescent hs1_not_desc, cs.length_simple]; rfl
  have hlen10 : cs.length (s₁ * s₀) = 2 := by
    rw [cs.not_isLeftDescent_iff.mp (hnot_ld 1 0 (by decide)), cs.length_simple]
  have hnot_rd : ¬ cs.IsRightDescent (s₀ * s₁) 0 := by
    rw [TauCeti.isRightDescent_permCoxeterSystem_iff]
    have hst : TauCeti.BraidGroup.strandSucc (n := 3) 0 = TauCeti.BraidGroup.strand (n := 3) 1 :=
      Fin.ext (by simp [TauCeti.BraidGroup.val_strandSucc, TauCeti.BraidGroup.val_strand])
    have hv1 : (s₀ * s₁) (TauCeti.BraidGroup.strandSucc (n := 3) 0) =
        TauCeti.BraidGroup.strandSucc (n := 3) 1 := by
      rw [Equiv.Perm.mul_apply, hst, show s₁ (TauCeti.BraidGroup.strand (n := 3) 1) =
        TauCeti.BraidGroup.strandSucc (n := 3) 1 by simp only [s₁, cs,
          TauCeti.permCoxeterSystem_simple, TauCeti.BraidGroup.transposition_eq_swap,
          Equiv.swap_apply_left]]
      exact permThree_apply_ne 0 _
        (by simp [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc])
        (by simp [TauCeti.BraidGroup.val_strandSucc])
    have hv0 : (s₀ * s₁) (TauCeti.BraidGroup.strand (n := 3) 0) =
        TauCeti.BraidGroup.strandSucc (n := 3) 0 := by
      rw [Equiv.Perm.mul_apply, permThree_apply_ne 1 _ (by simp [TauCeti.BraidGroup.val_strand])
        (by simp [TauCeti.BraidGroup.val_strand, TauCeti.BraidGroup.val_strandSucc])]
      simp only [s₀, cs, TauCeti.permCoxeterSystem_simple,
        TauCeti.BraidGroup.transposition_eq_swap, Equiv.swap_apply_left]
    rw [hv1, hv0, Fin.lt_def]; simp [TauCeti.BraidGroup.val_strandSucc]
  have hs10_min : ∀ j ∈ J, ¬ cs.IsLeftDescent (s₁ * s₀) j := fun j hj hd ↦ by
    rw [Set.mem_singleton_iff.mp hj] at hd; have hlen := cs.isLeftDescent_iff.mp hd
    have hlen01 : cs.length (s₀ * s₁) = 2 := by
      rw [← cs.length_inv (s₀ * s₁), mul_inv_rev, cs.inv_simple, cs.inv_simple, hlen10]
    have hlen_w0 : cs.length w₀ = 3 := by
      rw [show w₀ = (s₀ * s₁) * cs.simple 0 from rfl, cs.not_isRightDescent_iff.mp hnot_rd, hlen01]
    rw [show s₀ * (s₁ * s₀) = w₀ from (mul_assoc s₀ s₁ s₀).symm, hlen_w0, hlen10] at hlen; omega
  have hw0_J : cs.leftParabolicPart J w₀ = s₀ := by
    rw [show w₀ = s₀ * (s₁ * s₀) from mul_assoc s₀ s₁ s₀]
    exact cs.leftParabolicPart_mul_of_not_isLeftDescent hs0_mem hs10_min
  have hw0_R : cs.minimalRightCosetRep J w₀ = s₁ * s₀ := by
    rw [show w₀ = s₀ * (s₁ * s₀) from mul_assoc s₀ s₁ s₀]
    exact cs.minimalRightCosetRep_mul_of_not_isLeftDescent hs0_mem hs10_min
  have h1_leJ_w0 : cs.TwistedBruhatLE J 1 w₀ :=
    ⟨s₀, hs0_mem, by rw [hw0_J, cs.leftParabolicPart_one, one_mul, cs.inv_simple], by
      rw [hw0_R, cs.minimalRightCosetRep_one, mul_one]
      exact (cs.bruhatStep_simple_mul 1 (by rw [hlen10, cs.length_simple]; omega)).bruhatLE⟩
  have hinc : ∀ a b : Fin 2, a ≠ b → ¬ cs.BruhatLE (cs.simple a) (cs.simple b) := fun a b hab h ↦ by
    have := h.length_lt_of_ne (cs.simple_injective.ne hab)
    rw [cs.length_simple, cs.length_simple] at this; omega
  refine ⟨inferInstance,
    ⟨hs0_lt_1, hnot_s0_le_1, fun h ↦ hs0_lt_1.2 (hs0_lt_1.1.antisymm h), htlen_s0,
      cs.twistedLength_one J⟩,
    ⟨cs.twistedBruhatCovBy_iff.mpr ⟨hs0_lt_1.1, by rw [htlen_s0, cs.twistedLength_one]; norm_num⟩,
      cs.twistedBruhatCovBy_iff.mpr ⟨cs.twistedBruhatLE_of_mem_parabolic_of_not_isLeftDescent
        (one_mem _) hs1_not_desc, by rw [cs.twistedLength_one, htlen_s1]; norm_num⟩,
      fun h ↦ by
        have h2 := (cs.twistedBruhatCovBy_iff.mp h).2; rw [htlen_s0, htlen_s1] at h2; omega,
      hinc 0 1 (by decide), hinc 1 0 (by decide)⟩,
    ⟨⟨h1_leJ_w0, fun h ↦ by
        have := congrArg (cs.leftParabolicPart J) h
        rw [cs.leftParabolicPart_one, hw0_J] at this; exact cs.simple_ne_one 0 this.symm⟩,
      hw0_J, cs.leftParabolicPart_one J, by
        rw [hw0_J, cs.leftParabolicPart_one]; exact hnot_s0_le_1⟩⟩

end NonVacuity
end CoxeterSystem
