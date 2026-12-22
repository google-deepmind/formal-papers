module

public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.MunnSemilattice

/-!
# Fundamental Inverse Semigroups and Munn's Theorem

This module develops fundamental inverse semigroups and the strict compatibility of the natural
partial order under idempotent projections on top of
`PaperLib.GroupTheory.Semigroup.MunnSemilattice` and
`PaperLib.GroupTheory.Semigroup.InverseQuotient`:

1. **Strict natural partial order (`InverseSemigroup.StrictNaturalLE`)**: strict version $x \prec y$
   of `InverseSemigroup.NaturalLE`, together with preservation under left and right idempotent
   projections $x \mapsto x x^*$ and $x \mapsto x^* x$.
2. **Maximum idempotent-separating congruence (`InverseSemigroup.maxIdemSepCon`)**: the congruence
   $\mu = \{(s, t) \in S \times S \mid \forall e \in E(S),\; s e s^* = t e t^*\}$, proved to lie
   below Green's $\mathcal{H}$-relation and equal to the largest congruence contained in
   $\mathcal{H}$.
3. **Fundamental inverse semigroups (`InverseSemigroup.IsFundamental`)**: inverse semigroups in
   which the conjugation action $e \mapsto s e s^*$ on $E(S)$ separates distinct elements ($\mu =
   \Delta_S$), together with Munn's characterization (`isFundamental_iff_injective_munnRepHom`),
   the $\mathcal{H}$-congruence criterion, sufficiency of combinatoricity, and canonical instances
   (`PartialPerm X`, `Semigroup.InfSemigroup E`, and the group characterization `Subsingleton G`).

## Main declarations

- `InverseSemigroup.StrictNaturalLE`, `InverseSemigroup.strictNaturalLE_iff`,
  `InverseSemigroup.StrictNaturalLE.mul_star_self`,
  `InverseSemigroup.StrictNaturalLE.star_mul_self`.
- `InverseSemigroup.maxIdemSepCon`, `InverseSemigroup.mem_maxIdemSepCon_iff`,
  `InverseSemigroup.maxIdemSepCon_le_greenH`,
  `InverseSemigroup.le_maxIdemSepCon_of_le_greenH`.
- `InverseSemigroup.IsFundamental`, `InverseSemigroup.isFundamental_iff`,
  `InverseSemigroup.isFundamental_iff_maxIdemSepCon_eq_bot`,
  `InverseSemigroup.isFundamental_iff_injective_munnRepHom`,
  `InverseSemigroup.isFundamental_of_isCombinatorial`,
  `InverseSemigroup.isFundamental_partialPerm`,
  `InverseSemigroup.isFundamental_infSemigroup`,
  `InverseSemigroup.isFundamental_ofGroup_iff`.

## References

* Vladimir Manuilov, *Inverse semigroup of metrics on a double is fundamental*, arXiv:2512.14918
  (2025) (source licensed under CC BY 4.0).
-/

public section

namespace InverseSemigroup

section StrictNaturalOrder

variable {S : Type*} [InverseSemigroup S]

/-- Strict natural partial order $x \prec y$ on an inverse semigroup $S$, defined by
`NaturalLE x y ∧ x ≠ y`. -/
@[expose] def StrictNaturalLE (x y : S) : Prop := NaturalLE x y ∧ x ≠ y

/-- Definitional unfolding of `InverseSemigroup.StrictNaturalLE`. -/
lemma strictNaturalLE_def (x y : S) : StrictNaturalLE x y = (NaturalLE x y ∧ x ≠ y) := rfl

/-- Characterization of `InverseSemigroup.StrictNaturalLE`. -/
@[simp, grind =] theorem strictNaturalLE_iff {x y : S} :
    StrictNaturalLE x y ↔ NaturalLE x y ∧ x ≠ y := Iff.rfl

/-- Extract the underlying weak natural partial order from `StrictNaturalLE`. -/
lemma StrictNaturalLE.naturalLE {x y : S} (h : StrictNaturalLE x y) : NaturalLE x y := h.1

/-- Extract inequality from `StrictNaturalLE`. -/
lemma StrictNaturalLE.ne {x y : S} (h : StrictNaturalLE x y) : x ≠ y := h.2

/-- Irreflexivity of `StrictNaturalLE`. -/
theorem StrictNaturalLE.irrefl (x : S) : ¬ StrictNaturalLE x x := fun h ↦ h.2 rfl

/-- Asymmetry of `StrictNaturalLE`. -/
theorem StrictNaturalLE.not_symm {x y : S} (h : StrictNaturalLE x y) : ¬ StrictNaturalLE y x :=
  fun h' ↦ h.2 (h.1.antisymm h'.1)

/-- Transitivity of `StrictNaturalLE`. -/
theorem StrictNaturalLE.trans {x y z : S} (hxy : StrictNaturalLE x y)
    (hyz : StrictNaturalLE y z) : StrictNaturalLE x z :=
  ⟨hxy.1.trans hyz.1, fun hxz ↦ hxy.2 (hxy.1.antisymm (hxz ▸ hyz.1))⟩

/-- Weak left monotonicity under `StrictNaturalLE` and `NaturalLE`. -/
theorem StrictNaturalLE.trans_naturalLE {x y z : S} (hxy : StrictNaturalLE x y)
    (hyz : NaturalLE y z) : StrictNaturalLE x z :=
  ⟨hxy.1.trans hyz, fun hxz ↦ hxy.2 (hxy.1.antisymm (hxz ▸ hyz))⟩

/-- Weak right monotonicity under `NaturalLE` and `StrictNaturalLE`. -/
theorem NaturalLE.trans_strictNaturalLE {x y z : S} (hxy : NaturalLE x y)
    (hyz : StrictNaturalLE y z) : StrictNaturalLE x z :=
  ⟨hxy.trans hyz.1, fun hxz ↦ hyz.2 (hyz.1.antisymm (hxz ▸ hxy))⟩

/-- Involution `star` preserves `StrictNaturalLE`. -/
theorem StrictNaturalLE.star_mono {x y : S} (h : StrictNaturalLE x y) :
    StrictNaturalLE (star x) (star y) :=
  ⟨h.1.star_mono, fun hxy ↦ h.2 (by simpa only [star_star] using congrArg star hxy)⟩

/-- Strict compatibility with the left idempotent projection $x \mapsto x x^*$: if $x \prec y$ in
an inverse semigroup $S$, then $x x^* \prec y y^*$. -/
theorem StrictNaturalLE.mul_star_self {x y : S} (h : StrictNaturalLE x y) :
    StrictNaturalLE (x * star x) (y * star y) := by
  obtain ⟨f, hf, rfl⟩ := (exists_idempotent_mul_iff x y).mpr h.1
  have hf_star : star f = f := star_eq_self_of_mem_idempotents hf
  have hmul : (f * y) * star (f * y) = f * (y * star y) := by
    calc (f * y) * star (f * y) = f * ((y * star y) * f) := by
          simp only [star_mul, hf_star, mul_assoc]
      _ = f * (f * (y * star y)) := by
          rw [InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents y) hf]
      _ = f * (y * star y) := by
          rw [← mul_assoc, mem_idempotents_iff.mp hf]
  refine ⟨?_, fun heq ↦ h.2 ?_⟩
  · rw [hmul]
    exact (exists_idempotent_mul_iff _ _).mp ⟨f, hf, rfl⟩
  · calc f * y = (f * (y * star y)) * y := by rw [mul_assoc, InverseSemigroup.mul_star_mul_self y]
      _ = (y * star y) * y := by rw [← hmul, heq]
      _ = y := InverseSemigroup.mul_star_mul_self y

/-- Strict compatibility with the right idempotent projection $x \mapsto x^* x$: if $x \prec y$ in
an inverse semigroup $S$, then $x^* x \prec y^* y$. -/
theorem StrictNaturalLE.star_mul_self {x y : S} (h : StrictNaturalLE x y) :
    StrictNaturalLE (star x * x) (star y * y) := by
  simpa only [star_star] using h.star_mono.mul_star_self

end StrictNaturalOrder

section MaximumIdempotentSeparatingCongruence

/-- The **maximum idempotent-separating congruence** $\mu$ on an inverse semigroup $S$:
$(s, t) \in \mu \iff \forall e \in E(S),\; s e s^* = t e t^*$. -/
@[expose] def maxIdemSepCon (S : Type*) [InverseSemigroup S] : Con S where
  r s t := ∀ e ∈ idempotents S, s * e * star s = t * e * star t
  iseqv :=
    ⟨fun _ _ _ ↦ rfl,
     fun h e he ↦ (h e he).symm,
     fun h₁ h₂ e he ↦ (h₁ e he).trans (h₂ e he)⟩
  mul' {s₁ t₁ s₂ t₂} h₁ h₂ e he := by
    have h2 : s₂ * e * star s₂ = t₂ * e * star t₂ := h₂ e he
    calc (s₁ * s₂) * e * star (s₁ * s₂)
        = s₁ * (s₂ * e * star s₂) * star s₁ := by simp only [star_mul, mul_assoc]
      _ = s₁ * (t₂ * e * star t₂) * star s₁ := by rw [h2]
      _ = t₁ * (t₂ * e * star t₂) * star t₁ :=
          h₁ (t₂ * e * star t₂) (by
            simpa only [star_star] using conj_mem_idempotents (star t₂) he)
      _ = (t₁ * t₂) * e * star (t₁ * t₂) := by simp only [star_mul, mul_assoc]

section
variable {S : Type*} [InverseSemigroup S]

/-- Membership characterization for `InverseSemigroup.maxIdemSepCon`. -/
@[simp, grind =] theorem mem_maxIdemSepCon_iff {s t : S} :
    maxIdemSepCon S s t ↔ ∀ e ∈ idempotents S, s * e * star s = t * e * star t := Iff.rfl

private lemma mul_star_self_eq_of_maxIdemSepCon {s t : S} (h : maxIdemSepCon S s t) :
    s * star s = t * star t := by
  have ha : s * star s = t * (star s * s) * star t := by
    have h1 := h (star s * s) (star_mul_self_mem_idempotents s)
    simpa only [← mul_assoc s (star s) s, InverseSemigroup.mul_star_mul_self s] using h1
  have hb : t * star t = s * (star t * t) * star s := by
    have h1 := h (star t * t) (star_mul_self_mem_idempotents t)
    simpa only [← mul_assoc t (star t) t, InverseSemigroup.mul_star_mul_self t] using h1.symm
  have hle1 : (s * star s) * (t * star t) = t * star t := by
    calc (s * star s) * (t * star t)
        = (s * star s) * (s * (star t * t) * star s) := by rw [← hb]
      _ = ((s * star s * s) * (star t * t)) * star s := by simp only [mul_assoc]
      _ = s * (star t * t) * star s := by rw [InverseSemigroup.mul_star_mul_self s]
      _ = t * star t := hb.symm
  have hle2 : (t * star t) * (s * star s) = s * star s := by
    calc (t * star t) * (s * star s)
        = (t * star t) * (t * (star s * s) * star t) := by rw [← ha]
      _ = ((t * star t * t) * (star s * s)) * star t := by simp only [mul_assoc]
      _ = t * (star s * s) * star t := by rw [InverseSemigroup.mul_star_mul_self t]
      _ = s * star s := ha.symm
  rw [← hle2, InverseSemigroup.comm_of_idempotent (mul_star_self_mem_idempotents t)
    (mul_star_self_mem_idempotents s), hle1]

private lemma star_mul_self_le_of_maxIdemSepCon {s t : S} (h : maxIdemSepCon S s t) :
    NaturalLE (star t * t) (star s * s) := by
  have h1 : s * (star s * s) * star s = t * (star s * s) * star t :=
    h (star s * s) (star_mul_self_mem_idempotents s)
  have h2 : s * (star s * s) * star s = s * star s := by
    rw [← mul_assoc s (star s) s, InverseSemigroup.mul_star_mul_self s]
  have h3 : t * (star s * s) * star t = t * star t := by
    rw [← h1, h2, mul_star_self_eq_of_maxIdemSepCon h]
  have hle : (star t * t) * (star s * s) = star t * t := by
    calc (star t * t) * (star s * s)
        = (star t * t) * (star s * s) * (star t * t) := by
          rw [mul_assoc (star t * t) (star s * s) (star t * t),
            InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents s)
              (star_mul_self_mem_idempotents t),
            ← mul_assoc (star t * t) (star t * t) (star s * s),
            mem_idempotents_iff.mp (star_mul_self_mem_idempotents t)]
      _ = star t * (t * (star s * s) * star t) * t := by simp only [mul_assoc]
      _ = star t * (t * star t) * t := by rw [h3]
      _ = (star t * t * star t) * t := by simp only [mul_assoc]
      _ = star t * t := by rw [star_mul_self_mul_star t]
  rw [naturalLE_iff, star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents t)]
  calc star t * t = (star t * t) * (star s * s) := hle.symm
    _ = (star s * s) * (star t * t) := InverseSemigroup.comm_of_idempotent
          (star_mul_self_mem_idempotents t) (star_mul_self_mem_idempotents s)
    _ = star s * s * (star t * t) * (star t * t) := by
          rw [mul_assoc (star s * s), mem_idempotents_iff.mp (star_mul_self_mem_idempotents t)]

/-- Every $\mu$-related pair in an inverse semigroup lies in Green's $\mathcal{H}$-relation. -/
theorem maxIdemSepCon_le_greenH {s t : S} (h : maxIdemSepCon S s t) :
    Semigroup.GreenH s t :=
  ⟨greenL_iff_star_mul_eq.mpr
      ((star_mul_self_le_of_maxIdemSepCon ((maxIdemSepCon S).symm h)).antisymm
        (star_mul_self_le_of_maxIdemSepCon h)),
    greenR_iff_mul_star_eq.mpr (mul_star_self_eq_of_maxIdemSepCon h)⟩

/-- Every congruence on an inverse semigroup contained in Green's $\mathcal{H}$-relation is
contained in `InverseSemigroup.maxIdemSepCon`. -/
theorem le_maxIdemSepCon_of_le_greenH {ρ : Con S}
    (hρ : ∀ ⦃s t : S⦄, ρ s t → Semigroup.GreenH s t) :
    ρ ≤ maxIdemSepCon S := by
  intro s t hst e he
  have hrel : ρ (s * e * star s) (t * e * star t) :=
    (ρ.mul (ρ.mul hst (ρ.refl e)) (star_rel_of_rel ρ hst))
  have hH := hρ hrel
  have hi1 : s * e * star s ∈ idempotents S := by
    simpa only [star_star] using conj_mem_idempotents (star s) he
  have hi2 : t * e * star t ∈ idempotents S := by
    simpa only [star_star] using conj_mem_idempotents (star t) he
  have hr := greenR_iff_mul_star_eq.mp hH.greenR
  rwa [star_eq_self_of_mem_idempotents hi1, star_eq_self_of_mem_idempotents hi2,
    mem_idempotents_iff.mp hi1, mem_idempotents_iff.mp hi2] at hr

/-- `InverseSemigroup.maxIdemSepCon S` is idempotent-separating: any two idempotents related by
`maxIdemSepCon S` are equal. -/
theorem eq_of_maxIdemSepCon_of_mem_idempotents {e f : S}
    (he : e ∈ idempotents S) (hf : f ∈ idempotents S) (h : maxIdemSepCon S e f) : e = f := by
  have h1 : e = f * e * f := by
    have h0 := h e he
    rwa [star_eq_self_of_mem_idempotents he, mem_idempotents_iff.mp he,
      mem_idempotents_iff.mp he, star_eq_self_of_mem_idempotents hf] at h0
  have h2 : e * f * e = f := by
    have h0 := h f hf
    rwa [star_eq_self_of_mem_idempotents he, star_eq_self_of_mem_idempotents hf,
      mem_idempotents_iff.mp hf, mem_idempotents_iff.mp hf] at h0
  calc e = f * e * f := h1
    _ = f * (e * f) := mul_assoc f e f
    _ = f * (f * e) := by rw [InverseSemigroup.comm_of_idempotent he hf]
    _ = (f * f) * e := (mul_assoc f f e).symm
    _ = f * e := by rw [mem_idempotents_iff.mp hf]
    _ = e * f := InverseSemigroup.comm_of_idempotent hf he
    _ = (e * e) * f := by rw [mem_idempotents_iff.mp he]
    _ = e * (e * f) := mul_assoc e e f
    _ = e * (f * e) := by rw [InverseSemigroup.comm_of_idempotent he hf]
    _ = e * f * e := (mul_assoc e f e).symm
    _ = f := h2

end

end MaximumIdempotentSeparatingCongruence

section Fundamental

/-- An inverse semigroup $S$ is **fundamental** if its conjugation action
$\mu_s(e) = s e s^*$ on the idempotents $E(S)$ distinguishes distinct elements:
$(\forall e \in E(S),\; s e s^* = t e t^*) \implies s = t$. -/
@[expose] def IsFundamental (S : Type*) [InverseSemigroup S] : Prop :=
  ∀ ⦃s t : S⦄, (∀ e ∈ idempotents S, s * e * star s = t * e * star t) → s = t

/-- Definitional unfolding of `InverseSemigroup.IsFundamental`. -/
lemma isFundamental_def (S : Type*) [InverseSemigroup S] :
    IsFundamental S =
      (∀ ⦃s t : S⦄, (∀ e ∈ idempotents S, s * e * star s = t * e * star t) → s = t) := rfl

/-- Characterization of `InverseSemigroup.IsFundamental`. -/
@[simp, grind =] theorem isFundamental_iff (S : Type*) [InverseSemigroup S] :
    IsFundamental S ↔
      ∀ ⦃s t : S⦄, (∀ e ∈ idempotents S, s * e * star s = t * e * star t) → s = t := Iff.rfl

section
variable {S : Type*} [InverseSemigroup S]

/-- An inverse semigroup is fundamental if and only if its maximum idempotent-separating congruence
`maxIdemSepCon S` is the identity congruence `⊥`. -/
theorem isFundamental_iff_maxIdemSepCon_eq_bot :
    IsFundamental S ↔ maxIdemSepCon S = ⊥ :=
  ⟨fun h ↦ le_antisymm (fun _ _ hst ↦ h hst) bot_le,
   fun h _ _ hst ↦ (congrArg (fun ρ : Con S ↦ ρ _ _) h).mp hst⟩

/-- An inverse semigroup is fundamental if and only if every congruence contained in Green's
$\mathcal{H}$-relation is trivial. -/
theorem isFundamental_iff_forall_le_greenH_eq_bot :
    IsFundamental S ↔ ∀ ρ : Con S, (∀ ⦃s t : S⦄, ρ s t → Semigroup.GreenH s t) → ρ = ⊥ := by
  rw [isFundamental_iff_maxIdemSepCon_eq_bot]
  refine ⟨fun hbot ρ hρ ↦ le_antisymm ((le_maxIdemSepCon_of_le_greenH hρ).trans hbot.le) bot_le,
    fun h ↦ h (maxIdemSepCon S) fun _ _ hst ↦ maxIdemSepCon_le_greenH hst⟩

/-- Two elements of an inverse semigroup have the same image under Munn's representation
`munnRepHom S` if and only if they act identically on $E(S)$ by conjugation (`maxIdemSepCon S`). -/
theorem munnRepHom_eq_iff_maxIdemSepCon {s t : S} :
    munnRepHom S s = munnRepHom S t ↔ maxIdemSepCon S s t := by
  constructor
  · intro h e he
    have h_unop : munnPartialPerm s = munnPartialPerm t :=
      congrArg (fun u : semilatticePartialIso (Semigroup.IdempotentPoset S) ↦ u.val.unop) h
    have hs_eq : s * e * star s = s * (e * (star s * s)) * star s := by
      calc s * e * star s = (s * star s * s) * e * (star s * s * star s) := by
            rw [InverseSemigroup.mul_star_mul_self s, star_mul_self_mul_star s]
        _ = s * ((star s * s) * e) * (star s * s * star s) := by simp only [mul_assoc]
        _ = s * (e * (star s * s)) * (star s * s * star s) := by
            rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents s) he]
        _ = s * (e * (star s * s)) * star s := by rw [star_mul_self_mul_star s]
    have hss_dom : (⟨e * (star s * s), mul_mem_idempotents he (star_mul_self_mem_idempotents s)⟩ :
        Semigroup.IdempotentPoset S) ≤ ⟨star s * s, star_mul_self_mem_idempotents s⟩ := by
      rw [Semigroup.IdempotentPoset.le_iff_mul_eq_left]
      dsimp only
      rw [mul_assoc, mem_idempotents_iff.mp (star_mul_self_mem_idempotents s)]
    have h_dom_eq : (munnPartialPerm s).dom = (munnPartialPerm t).dom := by rw [h_unop]
    have hst_dom : (⟨e * (star s * s), mul_mem_idempotents he (star_mul_self_mem_idempotents s)⟩ :
        Semigroup.IdempotentPoset S) ≤ ⟨star t * t, star_mul_self_mem_idempotents t⟩ := by
      rw [← Set.mem_Iic, ← dom_munnPartialPerm t, ← h_dom_eq, dom_munnPartialPerm s, Set.mem_Iic]
      exact hss_dom
    have heval : munnPEquiv s
        ⟨e * (star s * s), mul_mem_idempotents he (star_mul_self_mem_idempotents s)⟩ =
        munnPEquiv t
          ⟨e * (star s * s), mul_mem_idempotents he (star_mul_self_mem_idempotents s)⟩ :=
      congrArg (fun f : PartialPerm (Semigroup.IdempotentPoset S) ↦
        f.toPEquiv ⟨e * (star s * s), mul_mem_idempotents he (star_mul_self_mem_idempotents s)⟩)
        h_unop
    rw [munnPEquiv_apply_of_le hss_dom, munnPEquiv_apply_of_le hst_dom, Option.some.injEq,
      Semigroup.IdempotentPoset.ext_iff] at heval
    dsimp only at heval
    have ht_dom_eq : (star s * s) = (star t * t) := by
      have hdom1 : (⟨star s * s, star_mul_self_mem_idempotents s⟩ :
          Semigroup.IdempotentPoset S) ∈ (munnPartialPerm t).dom := by
        rw [← h_dom_eq, dom_munnPartialPerm s, Set.mem_Iic]
      have hdom2 : (⟨star t * t, star_mul_self_mem_idempotents t⟩ :
          Semigroup.IdempotentPoset S) ∈ (munnPartialPerm s).dom := by
        rw [h_dom_eq, dom_munnPartialPerm t, Set.mem_Iic]
      rw [dom_munnPartialPerm t, Set.mem_Iic] at hdom1
      rw [dom_munnPartialPerm s, Set.mem_Iic] at hdom2
      exact congrArg Semigroup.IdempotentPoset.val
        (le_antisymm (a := (⟨star s * s, star_mul_self_mem_idempotents s⟩ :
          Semigroup.IdempotentPoset S)) hdom1 hdom2)
    have ht_eq : t * e * star t = t * (e * (star t * t)) * star t := by
      calc t * e * star t = (t * star t * t) * e * (star t * t * star t) := by
            rw [InverseSemigroup.mul_star_mul_self t, star_mul_self_mul_star t]
        _ = t * ((star t * t) * e) * (star t * t * star t) := by simp only [mul_assoc]
        _ = t * (e * (star t * t)) * (star t * t * star t) := by
            rw [InverseSemigroup.comm_of_idempotent (star_mul_self_mem_idempotents t) he]
        _ = t * (e * (star t * t)) * star t := by rw [star_mul_self_mul_star t]
    rw [hs_eq, heval, ht_dom_eq, ← ht_eq]
  · intro h
    refine Subtype.ext (MulOpposite.unop_injective (PartialPerm.ext_mem_iff fun a b ↦ ?_))
    rw [unop_coe_munnRepHom, unop_coe_munnRepHom, toPEquiv_munnPartialPerm,
      toPEquiv_munnPartialPerm, mem_munnPEquiv_iff, mem_munnPEquiv_iff,
      Semigroup.IdempotentPoset.le_iff_mul_eq_left,
      Semigroup.IdempotentPoset.le_iff_mul_eq_left]
    have hL : star s * s = star t * t :=
      greenL_iff_star_mul_eq.mp (maxIdemSepCon_le_greenH h).greenL
    dsimp only
    rw [hL, h a.val a.isIdempotent]

/-- **Munn's Fundamental Inverse Semigroup Theorem**: an inverse semigroup $S$ is fundamental if
and only if its Munn representation `munnRepHom S : S →ₙ* Σ(E(S))` is injective. -/
theorem isFundamental_iff_injective_munnRepHom :
    IsFundamental S ↔ Function.Injective (munnRepHom S) := by
  refine ⟨fun h s t hst ↦ h (munnRepHom_eq_iff_maxIdemSepCon.mp hst), fun h s t hst ↦ ?_⟩
  exact h (munnRepHom_eq_iff_maxIdemSepCon.mpr hst)

/-- Every combinatorial inverse semigroup is fundamental. -/
theorem isFundamental_of_isCombinatorial (h : Semigroup.IsCombinatorial S) :
    IsFundamental S := fun _ _ hst ↦ h (maxIdemSepCon_le_greenH hst)

/-- Every subsingleton inverse semigroup is fundamental. -/
theorem isFundamental_of_subsingleton [Subsingleton S] : IsFundamental S :=
  fun _ _ _ ↦ Subsingleton.elim _ _

end

end Fundamental

section CanonicalExamples

/-- Every symmetric inverse semigroup `PartialPerm X` is fundamental. -/
theorem isFundamental_partialPerm (X : Type*) : IsFundamental (PartialPerm X) := by
  intro f g hfg
  refine PartialPerm.ext_mem_iff fun x y ↦ ?_
  suffices key : ∀ (u v : PartialPerm X),
      (∀ e ∈ idempotents (PartialPerm X), u * e * star u = v * e * star v) →
      y ∈ u.toPEquiv x → y ∈ v.toPEquiv x by
    exact ⟨key f g hfg, key g f fun e he ↦ (hfg e he).symm⟩
  intro u v huv hy
  have h1 := huv (PartialPerm.partialId ({y} : Set X))
    (PartialPerm.partialId_mem_idempotents ({y} : Set X))
  have hx_dom : x ∈ (u * PartialPerm.partialId ({y} : Set X) * star u).toPEquiv x := by
    rw [PartialPerm.toPEquiv_mul, PartialPerm.toPEquiv_mul, PEquiv.mem_trans]
    refine ⟨y, ?_, ?_⟩
    · rw [PEquiv.mem_trans]
      exact ⟨y, hy, PartialPerm.mem_toPEquiv_partialId_iff.mpr ⟨Set.mem_singleton y, rfl⟩⟩
    · rw [PartialPerm.toPEquiv_star]
      exact (PEquiv.mem_iff_mem u.toPEquiv).mpr hy
  rw [h1, PartialPerm.toPEquiv_mul, PartialPerm.toPEquiv_mul, PEquiv.mem_trans] at hx_dom
  rcases hx_dom with ⟨z, hz1, hz2⟩
  rw [PEquiv.mem_trans] at hz1
  rcases hz1 with ⟨w, hvw, hw_id⟩
  obtain ⟨hw_mem, rfl⟩ := PartialPerm.mem_toPEquiv_partialId_iff.mp hw_id
  rw [Set.mem_singleton_iff] at hw_mem
  subst hw_mem
  exact hvw

/-- Every semilattice inverse semigroup `Semigroup.InfSemigroup E` is fundamental. -/
theorem isFundamental_infSemigroup (E : Type*) [SemilatticeInf E] :
    IsFundamental (Semigroup.InfSemigroup E) := by
  intro a b hab
  have ha := hab a (Semigroup.InfSemigroup.mem_idempotents a)
  have hb := hab b (Semigroup.InfSemigroup.mem_idempotents b)
  rw [Semigroup.InfSemigroup.star_eq, Semigroup.InfSemigroup.star_eq] at ha hb
  have ha' : a.val ≤ b.val := by
    have h0 := congrArg Semigroup.InfSemigroup.val ha
    simp only [Semigroup.InfSemigroup.mul_val, inf_idem] at h0
    rw [← inf_eq_left]
    calc a.val ⊓ b.val = (b.val ⊓ a.val) ⊓ b.val := by
          rw [inf_comm b.val a.val, inf_assoc, inf_idem]
      _ = a.val := h0.symm
  have hb' : b.val ≤ a.val := by
    have h0 := congrArg Semigroup.InfSemigroup.val hb
    simp only [Semigroup.InfSemigroup.mul_val, inf_idem] at h0
    rw [← inf_eq_left]
    calc b.val ⊓ a.val = a.val ⊓ b.val := inf_comm _ _
      _ = (a.val ⊓ b.val) ⊓ a.val := by rw [inf_right_comm, inf_idem]
      _ = b.val := h0
  exact Semigroup.InfSemigroup.ext (le_antisymm ha' hb')

/-- A group viewed as an inverse semigroup (`InverseSemigroup.ofGroup G`) is fundamental if and
only if it is trivial (`Subsingleton G`). -/
theorem isFundamental_ofGroup_iff {G : Type*} [Group G] :
    @IsFundamental G (ofGroup G) ↔ Subsingleton G := by
  let : InverseSemigroup G := ofGroup G
  constructor
  · intro h
    refine ⟨fun x y ↦ h fun e he ↦ ?_⟩
    rw [mem_idempotents_ofGroup_iff] at he
    rw [he]
    change x * 1 * x⁻¹ = y * 1 * y⁻¹
    simp only [mul_one, mul_inv_cancel]
  · intro _
    exact isFundamental_of_subsingleton

/-- Positive witness: `PartialPerm ℕ` is a fundamental inverse semigroup. -/
theorem isFundamental_partialPerm_nat : IsFundamental (PartialPerm ℕ) :=
  isFundamental_partialPerm ℕ

/-- Negative witness: `ofGroup (Multiplicative ℤ)` is a nontrivial inverse semigroup that is not
fundamental. -/
theorem not_isFundamental_ofGroup_multiplicative_int :
    ¬ @IsFundamental (Multiplicative ℤ) (ofGroup (Multiplicative ℤ)) := by
  rw [isFundamental_ofGroup_iff, not_subsingleton_iff_nontrivial]
  exact ⟨⟨Multiplicative.ofAdd 0, Multiplicative.ofAdd 1, by decide⟩⟩

end CanonicalExamples

end InverseSemigroup
