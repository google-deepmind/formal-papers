module

public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Data.Set.Function

/-!
# Commuting Relative Inverses in Semigroups and Endofunction Monoids

This module develops **commuting relative inverses** (group inverses) in arbitrary semigroups and
endofunction monoids, including uniqueness, centralizer inheritance, product formulas, and the
range-bijection characterization for endofunctions.

## Main declarations

- `Semigroup.IsRelInv`, `Semigroup.HasRelInv`, `Semigroup.IsRelInv.unique`,
  `Semigroup.IsRelInv.symm`, `Semigroup.IsRelInv.isIdempotentElem_mul`,
  `Semigroup.IsRelInv.commute_of_commute`, `Semigroup.IsRelInv.mul_of_comm_idem`: commuting
  relative inverses in an arbitrary semigroup.
- `Function.IsRelInv`, `Function.HasRelInv`, `Function.relInv`, `Function.relIdem`,
  `Function.HasRelInv.bijective_restrict_range`, `Function.HasRelInv.relIdem_eq_id_iff_bijective`,
  `Function.HasRelInv.of_bijOn_range`, `Function.hasRelInv_iff_bijOn_range`,
  `Function.exists_hasRelInv_and_not_bijective`, `Function.exists_not_hasRelInv`: commuting
  relative inverses for endofunctions under composition, range-bijection characterization, and
  separation witnesses.

## References

* Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, *Quasi racks, quasi bijective and quasi
  non-degenerate set-theoretic solutions of the Yang-Baxter equation*, arXiv:2512.04215 (2026)
  (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Commuting Relative Inverses in Semigroups -/

namespace Semigroup
section CommutingRelInv
variable {S : Type*} [Semigroup S]

/-- An element $x \in S$ is a *commuting relative inverse* (group inverse) of $a \in S$ if
$a x a = a$, $x a x = x$, and $a x = x a$. -/
@[expose] def IsRelInv (a x : S) : Prop := a * x * a = a ∧ x * a * x = x ∧ a * x = x * a

lemma isRelInv_def (a x : S) :
    IsRelInv a x = (a * x * a = a ∧ x * a * x = x ∧ a * x = x * a) := rfl

@[simp, grind =] lemma isRelInv_iff (a x : S) :
    IsRelInv a x ↔ a * x * a = a ∧ x * a * x = x ∧ a * x = x * a := Iff.rfl

/-- An element $a \in S$ admits a commuting relative inverse if there exists $x \in S$ satisfying
`Semigroup.IsRelInv a x`. -/
@[expose] def HasRelInv (a : S) : Prop := ∃ x : S, IsRelInv a x

lemma hasRelInv_def (a : S) : HasRelInv a = ∃ x : S, IsRelInv a x := rfl

@[simp, grind =] lemma hasRelInv_iff (a : S) : HasRelInv a ↔ ∃ x : S, IsRelInv a x := Iff.rfl

namespace IsRelInv

/-- Uniqueness of commuting relative inverses in any semigroup. -/
theorem unique {a x y : S} (hx : IsRelInv a x) (hy : IsRelInv a y) : x = y := by
  have hax : a * x = a * y := calc
    a * x = (a * y * a) * x := by rw [hy.1]
    _ = y * (a * (a * x)) := by rw [hy.2.2, mul_assoc, mul_assoc]
    _ = y * (a * (x * a)) := by rw [hx.2.2]
    _ = y * (a * x * a) := by rw [← mul_assoc a x a]
    _ = a * y := by rw [hx.1, hy.2.2]
  calc x = x * a * x := hx.2.1.symm
    _ = x * (a * y) := by rw [mul_assoc, hax]
    _ = (a * x) * y := by rw [← mul_assoc, hx.2.2]
    _ = y * a * y := by rw [hax, hy.2.2]
    _ = y := hy.2.1

/-- Symmetry of `Semigroup.IsRelInv`. -/
theorem symm {a x : S} (h : IsRelInv a x) : IsRelInv x a := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- If $x$ is a commuting relative inverse of $a$, then $a x$ is idempotent. -/
theorem isIdempotentElem_mul {a x : S} (h : IsRelInv a x) : IsIdempotentElem (a * x) := by
  change (a * x) * (a * x) = a * x; rw [← mul_assoc, h.1]

/-- Any element commuting with $a$ also commutes with its commuting relative inverse $x$. -/
theorem commute_of_commute {a x c : S} (h : IsRelInv a x) (hc : a * c = c * a) :
    x * c = c * x := by
  have h1 : x * c = x * c * a * x := calc
    x * c = (x * a * x) * c := by rw [h.2.1]
    _ = x * (x * a) * c := by rw [mul_assoc x a x, h.2.2]
    _ = (x * x) * (a * c) := by simp only [mul_assoc]
    _ = (x * x) * (c * a) := by rw [hc]
    _ = (x * x * c) * (a * x * a) := by rw [h.1]; simp only [mul_assoc]
    _ = (x * x) * (c * a) * (x * a) := by simp only [mul_assoc]
    _ = (x * x) * (a * c) * (x * a) := by rw [hc]
    _ = (x * (x * a)) * (c * (x * a)) := by simp only [mul_assoc]
    _ = (x * (a * x)) * (c * (a * x)) := by rw [← h.2.2]
    _ = ((x * a * x) * c) * (a * x) := by simp only [mul_assoc]
    _ = x * c * a * x := by rw [h.2.1, ← mul_assoc]
  have h2 : c * x = x * c * a * x := calc
    c * x = c * (x * a * x) := by rw [h.2.1]
    _ = c * (a * x * x) := by rw [← h.2.2]
    _ = (c * a) * (x * x) := by simp only [mul_assoc]
    _ = (a * c) * (x * x) := by rw [hc]
    _ = (a * x * a) * c * (x * x) := by rw [h.1]
    _ = x * (a * (a * c)) * (x * x) := by rw [h.2.2]; simp only [mul_assoc]
    _ = x * (a * (c * a)) * (x * x) := by rw [hc]
    _ = x * ((c * a) * a) * (x * x) := by rw [← mul_assoc a c a, hc]
    _ = (x * c * a) * (a * x * x) := by simp only [mul_assoc]
    _ = (x * c * a) * (x * a * x) := by rw [h.2.2]
    _ = x * c * a * x := by rw [h.2.1]
  exact h1.trans h2.symm

/-- If $a'$ and $b'$ are commuting relative inverses of $a$ and $b$, and the idempotents $a a'$
and $b b'$ commute with $b$ and $a$ respectively, then $b' a'$ is the commuting relative inverse of
$a b$, with idempotent $(a b)(b' a') = (a a')(b b')$. -/
theorem mul_of_comm_idem {a a' b b' : S} (ha : IsRelInv a a') (hb : IsRelInv b b')
    (hab : (a * a') * b = b * (a * a')) (hba : (b * b') * a = a * (b * b')) :
    IsRelInv (a * b) (b' * a') ∧ (a * b) * (b' * a') = (a * a') * (b * b') := by
  have hab' : (a * a') * b' = b' * (a * a') := (hb.commute_of_commute hab.symm).symm
  have hcomm_e : (b * b') * (a * a') = (a * a') * (b * b') := calc
    (b * b') * (a * a') = b * (b' * (a * a')) := mul_assoc _ _ _
    _ = b * ((a * a') * b') := by rw [hab']
    _ = (b * (a * a')) * b' := (mul_assoc _ _ _).symm
    _ = ((a * a') * b) * b' := by rw [hab]
    _ = (a * a') * (b * b') := mul_assoc _ _ _
  have hprod : (a * b) * (b' * a') = (a * a') * (b * b') := calc
    (a * b) * (b' * a') = a * (b * b') * a' := by simp only [mul_assoc]
    _ = (b * b') * (a * a') := by rw [← hba, mul_assoc]
    _ = (a * a') * (b * b') := hcomm_e
  have hprod' : (b' * a') * (a * b) = (a * a') * (b * b') := calc
    (b' * a') * (a * b) = b' * ((a' * a) * b) := by simp only [mul_assoc]
    _ = b' * ((a * a') * b) := by rw [← ha.2.2]
    _ = (b' * b) * (a * a') := by rw [hab, mul_assoc]
    _ = (b * b') * (a * a') := by rw [hb.2.2]
    _ = (a * a') * (b * b') := hcomm_e
  refine ⟨⟨?_, ?_, hprod.trans hprod'.symm⟩, hprod⟩
  · calc (a * b) * (b' * a') * (a * b) = ((a * a') * (b * b')) * (a * b) := by rw [hprod]
      _ = (a * a') * (((b * b') * a) * b) := by simp only [mul_assoc]
      _ = (a * a' * a) * (b * b' * b) := by rw [hba]; simp only [mul_assoc]
      _ = a * b := by rw [ha.1, hb.1]
  · calc (b' * a') * (a * b) * (b' * a') = ((a * a') * (b * b')) * (b' * a') := by rw [hprod']
      _ = (a * a') * ((b * b' * b') * a') := by simp only [mul_assoc]
      _ = (a * a') * (b' * a') := by rw [hb.2.2, hb.2.1]
      _ = ((a * a') * b') * a' := (mul_assoc _ _ _).symm
      _ = b' * (a' * a * a') := by rw [hab', ha.2.2, mul_assoc, mul_assoc]
      _ = b' * a' := by rw [ha.2.1]

end IsRelInv
end CommutingRelInv
end Semigroup

/-! ### 2. Commuting Relative Inverses of Endofunctions -/

namespace Function
section EndofunctionRelInv
variable {X : Type*}

/-- An endofunction $g : X \to X$ is a *commuting relative inverse* of $f : X \to X$ if
$f \circ g \circ f = f$, $g \circ f \circ g = g$, and $f \circ g = g \circ f$. -/
@[expose] def IsRelInv (f g : X → X) : Prop := f ∘ g ∘ f = f ∧ g ∘ f ∘ g = g ∧ f ∘ g = g ∘ f

lemma isRelInv_def (f g : X → X) :
    IsRelInv f g = (f ∘ g ∘ f = f ∧ g ∘ f ∘ g = g ∧ f ∘ g = g ∘ f) := rfl

@[simp, grind =] lemma isRelInv_iff (f g : X → X) :
    IsRelInv f g ↔ f ∘ g ∘ f = f ∧ g ∘ f ∘ g = g ∧ f ∘ g = g ∘ f := Iff.rfl

/-- An endofunction $f : X \to X$ admits a commuting relative inverse if there exists $g : X \to X$
satisfying `Function.IsRelInv f g`. -/
@[expose] def HasRelInv (f : X → X) : Prop := ∃ g : X → X, IsRelInv f g

lemma hasRelInv_def (f : X → X) : HasRelInv f = ∃ g : X → X, IsRelInv f g := rfl

@[simp, grind =] lemma hasRelInv_iff (f : X → X) :
    HasRelInv f ↔ ∃ g : X → X, IsRelInv f g := Iff.rfl

/-- Equivalence between `Function.IsRelInv` and `Semigroup.IsRelInv` in `Function.End X`. -/
theorem isRelInv_iff_semigroup (f g : X → X) :
    IsRelInv f g ↔ Semigroup.IsRelInv (S := Function.End X) f g := Iff.rfl

/-- The canonical commuting relative inverse `Function.relInv f` of $f : X \to X$, defined as the
unique relative inverse when `Function.HasRelInv f` holds and `id` otherwise. -/
@[expose] noncomputable def relInv (f : X → X) : X → X := by
  classical
  exact if h : HasRelInv f then Classical.choose h else id

lemma relInv_def (f : X → X) :
    relInv f = @dite _ (HasRelInv f) (Classical.propDecidable _)
      (fun h ↦ Classical.choose h) (fun _ ↦ id) := rfl

/-- The idempotent projection $e_f = f \circ f^-$ associated with an endofunction $f : X \to X$. -/
@[expose] noncomputable def relIdem (f : X → X) : X → X := f ∘ relInv f

lemma relIdem_def (f : X → X) : relIdem f = f ∘ relInv f := rfl

@[simp, grind =] lemma relIdem_apply (f : X → X) (x : X) : relIdem f x = f (relInv f x) := rfl

namespace IsRelInv

/-- Uniqueness of commuting relative inverses for endofunctions. -/
theorem unique {f g h : X → X} (hg : IsRelInv f g) (hh : IsRelInv f h) : g = h :=
  Semigroup.IsRelInv.unique (S := Function.End X) hg hh

/-- Symmetry of `Function.IsRelInv`. -/
theorem symm {f g : X → X} (h : IsRelInv f g) : IsRelInv g f := ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Every idempotent endofunction is its own commuting relative inverse. -/
theorem of_idem {f : X → X} (hf : f ∘ f = f) : IsRelInv f f :=
  ⟨by rw [hf, hf], by rw [hf, hf], rfl⟩

/-- If `Function.IsRelInv f g`, then `g = Function.relInv f`. -/
theorem eq_relInv {f g : X → X} (h : IsRelInv f g) : g = relInv f := by
  have hhas : HasRelInv f := ⟨g, h⟩
  rw [relInv_def, dite_eq_left_of_eq_true (eq_true hhas)]
  exact h.unique (Classical.choose_spec hhas)

/-- If `Function.IsRelInv f g`, then `f ∘ g = Function.relIdem f`. -/
theorem comp_eq_relIdem {f g : X → X} (h : IsRelInv f g) : f ∘ g = relIdem f := by
  rw [relIdem_def, ← h.eq_relInv]

end IsRelInv

namespace HasRelInv

/-- If `Function.HasRelInv f`, then `Function.relInv f` is a commuting relative inverse of `f`. -/
theorem isRelInv_relInv {f : X → X} (h : HasRelInv f) : IsRelInv f (relInv f) := by
  rw [relInv_def, dite_eq_left_of_eq_true (eq_true h)]
  exact Classical.choose_spec h

/-- $f \circ f^- \circ f = f$ whenever `Function.HasRelInv f`. -/
theorem comp_relInv_comp_self {f : X → X} (h : HasRelInv f) : f ∘ relInv f ∘ f = f :=
  h.isRelInv_relInv.1

/-- $f^- \circ f \circ f^- = f^-$ whenever `Function.HasRelInv f`. -/
theorem relInv_comp_self_comp_relInv {f : X → X} (h : HasRelInv f) :
    relInv f ∘ f ∘ relInv f = relInv f := h.isRelInv_relInv.2.1

/-- $e_f = f^- \circ f$ whenever `Function.HasRelInv f`. -/
theorem relIdem_eq_relInv_comp {f : X → X} (h : HasRelInv f) : relIdem f = relInv f ∘ f :=
  h.isRelInv_relInv.2.2

/-- $f \circ e_f = f$ whenever `Function.HasRelInv f`. -/
theorem comp_relIdem {f : X → X} (h : HasRelInv f) : f ∘ relIdem f = f := by
  rw [h.relIdem_eq_relInv_comp]; exact h.comp_relInv_comp_self

/-- $e_f \circ f = f$ whenever `Function.HasRelInv f`. -/
theorem relIdem_comp {f : X → X} (h : HasRelInv f) : relIdem f ∘ f = f :=
  h.comp_relInv_comp_self

/-- $f^- \circ e_f = f^-$ whenever `Function.HasRelInv f`. -/
theorem relInv_comp_relIdem {f : X → X} (h : HasRelInv f) : relInv f ∘ relIdem f = relInv f :=
  h.relInv_comp_self_comp_relInv

/-- $e_f \circ f^- = f^-$ whenever `Function.HasRelInv f`. -/
theorem relIdem_comp_relInv {f : X → X} (h : HasRelInv f) : relIdem f ∘ relInv f = relInv f := by
  rw [h.relIdem_eq_relInv_comp]; exact h.relInv_comp_self_comp_relInv

/-- $e_f \circ e_f = e_f$ whenever `Function.HasRelInv f`. -/
theorem relIdem_idem {f : X → X} (h : HasRelInv f) : relIdem f ∘ relIdem f = relIdem f :=
  Semigroup.IsRelInv.isIdempotentElem_mul (S := Function.End X) h.isRelInv_relInv

/-- $(f^-)^- = f$ whenever `Function.HasRelInv f`. -/
theorem relInv_relInv {f : X → X} (h : HasRelInv f) : relInv (relInv f) = f :=
  h.isRelInv_relInv.symm.eq_relInv.symm

/-- $e_{f^-} = e_f$ whenever `Function.HasRelInv f`. -/
theorem relIdem_relInv {f : X → X} (h : HasRelInv f) : relIdem (relInv f) = relIdem f := by
  rw [relIdem_def, h.relInv_relInv, ← h.relIdem_eq_relInv_comp]

/-- $(e_f)^- = e_f$ whenever `Function.HasRelInv f`. -/
theorem relInv_relIdem {f : X → X} (h : HasRelInv f) : relInv (relIdem f) = relIdem f :=
  (IsRelInv.of_idem h.relIdem_idem).eq_relInv.symm

/-- $e_{e_f} = e_f$ whenever `Function.HasRelInv f`. -/
theorem relIdem_relIdem {f : X → X} (h : HasRelInv f) : relIdem (relIdem f) = relIdem f := by
  rw [relIdem_def, h.relInv_relIdem, h.relIdem_idem]

/-- Any endofunction commuting with $f$ commutes with $f^-$. -/
theorem comm_relInv_of_comm {f c : X → X} (h : HasRelInv f) (hc : f ∘ c = c ∘ f) :
    relInv f ∘ c = c ∘ relInv f :=
  Semigroup.IsRelInv.commute_of_commute (S := Function.End X) h.isRelInv_relInv hc

/-- Any endofunction commuting with $f$ commutes with $e_f$. -/
theorem comm_relIdem_of_comm {f c : X → X} (h : HasRelInv f) (hc : f ∘ c = c ∘ f) :
    relIdem f ∘ c = c ∘ relIdem f := by
  calc relIdem f ∘ c = f ∘ (relInv f ∘ c) := rfl
    _ = f ∘ (c ∘ relInv f) := by rw [h.comm_relInv_of_comm hc]
    _ = (c ∘ f) ∘ relInv f := by change (f ∘ c) ∘ relInv f = _; rw [hc]
    _ = c ∘ relIdem f := rfl

/-- Product rule for commuting relative inverses when $e_f$ commutes with $g$ and $e_g$ commutes
with $f$. -/
theorem comp_of_comm_relIdem {f g : X → X} (hf : HasRelInv f) (hg : HasRelInv g)
    (hfg : relIdem f ∘ g = g ∘ relIdem f) (hgf : relIdem g ∘ f = f ∘ relIdem g) :
    IsRelInv (f ∘ g) (relInv g ∘ relInv f) ∧
      relInv (f ∘ g) = relInv g ∘ relInv f ∧
      relIdem (f ∘ g) = relIdem f ∘ relIdem g := by
  have hf' : Semigroup.IsRelInv (S := Function.End X) f (relInv f) := hf.isRelInv_relInv
  have hg' : Semigroup.IsRelInv (S := Function.End X) g (relInv g) := hg.isRelInv_relInv
  obtain ⟨hrel', hidem'⟩ := Semigroup.IsRelInv.mul_of_comm_idem hf' hg' hfg hgf
  have hrel : IsRelInv (f ∘ g) (relInv g ∘ relInv f) := hrel'
  exact ⟨hrel, hrel.eq_relInv.symm, by rw [relIdem_def, ← hrel.eq_relInv]; exact hidem'⟩

/-- If $f$ has a commuting relative inverse, then $f$ maps $\mathrm{range}(f)$ bijectively onto
itself. -/
theorem bijective_restrict_range {f : X → X} (h : HasRelInv f) :
    Set.BijOn f (Set.range f) (Set.range f) := by
  refine ⟨fun y _ ↦ ⟨y, rfl⟩, fun y₁ hy₁ y₂ hy₂ heq ↦ ?_, fun y hy ↦ ?_⟩
  · rcases hy₁ with ⟨x₁, rfl⟩; rcases hy₂ with ⟨x₂, rfl⟩
    have h1 := congr_fun h.relIdem_comp x₁
    have h2 := congr_fun h.relIdem_comp x₂
    simp only [Function.comp_apply, h.relIdem_eq_relInv_comp] at h1 h2
    calc f x₁ = relInv f (f (f x₁)) := h1.symm
      _ = relInv f (f (f x₂)) := by rw [heq]
      _ = f x₂ := h2
  · rcases hy with ⟨x, rfl⟩
    exact ⟨f (relInv f x), ⟨relInv f x, rfl⟩, congr_fun h.comp_relIdem x⟩

/-- Every bijective endofunction has a commuting relative inverse equal to `Function.invFun f`,
with associated idempotent `id`. -/
theorem of_bijective {f : X → X} (hf : Function.Bijective f) :
    HasRelInv f ∧ relIdem f = id ∧ ∀ [Nonempty X], relInv f = Function.invFun f := by
  rcases isEmpty_or_nonempty X with hE | hNE
  · refine ⟨⟨id, funext fun x ↦ isEmptyElim x, funext fun x ↦ isEmptyElim x, rfl⟩,
      funext fun x ↦ isEmptyElim x, fun {_} ↦ isEmptyElim (Classical.arbitrary X)⟩
  · have hleft : Function.invFun f ∘ f = id := Function.invFun_comp hf.1
    have hright : f ∘ Function.invFun f = id := funext (Function.rightInverse_invFun hf.2)
    have hinv : IsRelInv f (Function.invFun f) :=
      ⟨by rw [hleft]; rfl, by rw [hright]; rfl, hright.trans hleft.symm⟩
    refine ⟨⟨Function.invFun f, hinv⟩, ?_, fun {_} ↦ hinv.eq_relInv.symm⟩
    rw [← hinv.comp_eq_relIdem, hright]

/-- For an endofunction with a commuting relative inverse, `relIdem f = id` iff `f` is bijective. -/
theorem relIdem_eq_id_iff_bijective {f : X → X} (h : HasRelInv f) :
    relIdem f = id ↔ Function.Bijective f := by
  refine ⟨fun hid ↦ ?_, fun hbij ↦ (of_bijective hbij).2.1⟩
  have h2 : relInv f ∘ f = id := h.relIdem_eq_relInv_comp.symm.trans hid
  exact ⟨Function.LeftInverse.injective (congr_fun h2),
    Function.RightInverse.surjective (congr_fun hid)⟩

/-- An endofunction $f : X \to X$ admits a commuting relative inverse whenever $f$ maps
$\mathrm{range}(f)$ bijectively onto itself (`Set.BijOn f (Set.range f) (Set.range f)`). -/
theorem of_bijOn_range {f : X → X} (hbij : Set.BijOn f (Set.range f) (Set.range f)) :
    HasRelInv f := by
  classical
  have hsurj : ∀ y : Set.range f, ∃ z : Set.range f, f z.val = y.val := fun y ↦ by
    obtain ⟨z, hz, hzy⟩ := hbij.2.2 y.property; exact ⟨⟨z, hz⟩, hzy⟩
  let invR : Set.range f → Set.range f := fun y ↦ Classical.choose (hsurj y)
  have hinvR_right : ∀ y : Set.range f, f (invR y).val = y.val :=
    fun y ↦ Classical.choose_spec (hsurj y)
  have hinvR_left : ∀ z : Set.range f, (invR ⟨f z.val, ⟨z.val, rfl⟩⟩).val = z.val := fun z ↦
    hbij.2.1 (invR ⟨f z.val, ⟨z.val, rfl⟩⟩).property z.property (hinvR_right ⟨f z.val, ⟨z.val,
      rfl⟩⟩)
  let g : X → X := fun x ↦ (invR (invR ⟨f x, ⟨x, rfl⟩⟩)).val
  have hfg : ∀ x : X, f (g x) = (invR ⟨f x, ⟨x, rfl⟩⟩).val := fun x ↦
    hinvR_right (invR ⟨f x, ⟨x, rfl⟩⟩)
  have hgf : ∀ x : X, g (f x) = (invR ⟨f x, ⟨x, rfl⟩⟩).val := fun x ↦ by
    change (invR (invR ⟨f (f x), ⟨f x, rfl⟩⟩)).val = (invR ⟨f x, ⟨x, rfl⟩⟩).val
    have heq : invR ⟨f (f x), ⟨f x, rfl⟩⟩ = ⟨f x, ⟨x, rfl⟩⟩ :=
      Subtype.ext (hinvR_left ⟨f x, ⟨x, rfl⟩⟩)
    rw [heq]
  refine ⟨g, funext fun x ↦ ?_, funext fun x ↦ ?_, funext fun x ↦ ?_⟩
  · simp only [Function.comp_apply, hgf x]; exact hinvR_right ⟨f x, ⟨x, rfl⟩⟩
  · simp only [Function.comp_apply, hfg x]
    have heq : invR ⟨f (invR ⟨f x, ⟨x, rfl⟩⟩).val, ⟨(invR ⟨f x, ⟨x, rfl⟩⟩).val, rfl⟩⟩ =
        invR ⟨f x, ⟨x, rfl⟩⟩ := by
      congr 1; exact Subtype.ext (hinvR_right ⟨f x, ⟨x, rfl⟩⟩)
    change (invR (invR ⟨f (invR ⟨f x, ⟨x, rfl⟩⟩).val, _⟩)).val = (invR (invR ⟨f x, ⟨x, rfl⟩⟩)).val
    rw [heq]
  · simp only [Function.comp_apply, hfg x, hgf x]

end HasRelInv

/-- Characterization of commuting relative invertibility for endofunctions: `Function.HasRelInv f`
holds if and only if `f` maps `Set.range f` bijectively onto itself. -/
theorem hasRelInv_iff_bijOn_range (f : X → X) :
    HasRelInv f ↔ Set.BijOn f (Set.range f) (Set.range f) :=
  ⟨HasRelInv.bijective_restrict_range, HasRelInv.of_bijOn_range⟩

/-- Nontrivial non-bijective witness: there exists a map `Bool → Bool` admitting a commuting
relative inverse that is not bijective. -/
theorem exists_hasRelInv_and_not_bijective :
    ∃ f : Bool → Bool, HasRelInv f ∧ ¬ Function.Bijective f :=
  ⟨fun _ ↦ false, ⟨fun _ ↦ false, IsRelInv.of_idem rfl⟩,
    fun hbij ↦ Bool.false_ne_true (hbij.1 (rfl : (fun _ : Bool ↦ false) false = false))⟩

/-- Negative witness: there exists a map `Fin 3 → Fin 3` (`0 ↦ 0, 1 ↦ 0, 2 ↦ 1`) that does not admit
a commuting relative inverse. -/
theorem exists_not_hasRelInv : ∃ f : Fin 3 → Fin 3, ¬ HasRelInv f := by
  let f : Fin 3 → Fin 3 := fun | 0 => 0 | 1 => 0 | 2 => 1
  refine ⟨f, fun h ↦ ?_⟩
  have hbij := h.bijective_restrict_range
  have h0 : (0 : Fin 3) ∈ Set.range f := ⟨0, rfl⟩
  have h1 : (1 : Fin 3) ∈ Set.range f := ⟨2, rfl⟩
  have heq : f 0 = f 1 := rfl
  exact absurd (hbij.2.1 h0 h1 heq) (by decide)

end EndofunctionRelInv
end Function
