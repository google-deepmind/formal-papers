module

public import PaperLib.RepresentationTheory.Quiver.BurnsideDensity
public import PaperLib.RepresentationTheory.Quiver.StrongConnectivity

/-!
# Transport and Arrow-Contraction Lifting for Burnside Surjectivity

This module develops two structural tools for constructing positively Burnside-surjective quiver
representations (`TauCeti.RepSpace.IsPosBurnsideSurjective`):

1. **Vertexwise transport**: conjugation of `TauCeti.RepSpace` along vertexwise linear
   equivalences `∀ a : Q, V a ≃ₗ[k] W a`, intertwining path evaluations and preserving
   `IsPosBurnsideSurjective`.
2. **Unique-bridge contraction lift**: given distinct vertices `u ≠ v` in a finite quiver `Q`
   with `d u = d v`, a unique arrow `u ⟶ v`, no other outgoing arrows from `u`, and no other
   incoming arrows into `v`, any positively Burnside-surjective representation on the contracted
   quiver `Quiver.ContractedQuiver u v` lifts to a positively Burnside-surjective representation of
   dimension vector `d` on `Q` over any field `k`.

## Main declarations

* `TauCeti.RepSpace.transport`, `TauCeti.RepSpace.evalPath_transport`,
  `TauCeti.RepSpace.isPosBurnsideSurjective_transport`: conjugation of `RepSpace` along vertexwise
  linear equivalences and preservation of `IsPosBurnsideSurjective`.
* `Quiver.exists_posBurnside_arrowContraction`: lifting `IsPosBurnsideSurjective` along
  `Quiver.ContractedQuiver u v` over any field.

## Source correspondence

* L. Le Bruyn and C. Procesi, *Semisimple representations of quivers*, Trans. Amer. Math. Soc.
  **317** (1990), no. 2, 585--598, Theorem 1 (arrow-contraction reduction step).

## References

* Lydia Gösmann, *A nilpotent version of the first Kac conjecture*, arXiv:2610.37207 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

/-! ### 1. Vertexwise Transport of `TauCeti.RepSpace` -/

namespace TauCeti.RepSpace

section Transport

universe u v w t₁ t₂

variable {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
  {V : Q → Type t₁} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
  {W : Q → Type t₂} [∀ a, AddCommGroup (W a)] [∀ a, Module k (W a)]

/-- Transport a `RepSpace` representation along vertexwise linear equivalences `V a ≃ₗ[k] W a`. -/
@[expose] def transport (e : ∀ a : Q, V a ≃ₗ[k] W a) (x : RepSpace k Q V) : RepSpace k Q W :=
  fun a b f ↦ (e b).toLinearMap ∘ₗ (x a b f) ∘ₗ (e a).symm.toLinearMap

/-- Unfolding lemma for `TauCeti.RepSpace.transport`. -/
theorem transport_def (e : ∀ a : Q, V a ≃ₗ[k] W a) (x : RepSpace k Q V) :
    transport e x = fun a b f ↦ (e b).toLinearMap ∘ₗ (x a b f) ∘ₗ (e a).symm.toLinearMap := rfl

/-- Evaluation of `transport e x` on an arrow `f : a ⟶ b`. -/
@[simp, grind =]
theorem transport_apply (e : ∀ a : Q, V a ≃ₗ[k] W a) (x : RepSpace k Q V)
    (a b : Q) (f : a ⟶ b) :
    transport e x a b f = (e b).toLinearMap ∘ₗ (x a b f) ∘ₗ (e a).symm.toLinearMap := rfl

/-- Path evaluations intertwine vertexwise linear equivalences under `transport`. -/
theorem evalPath_transport (e : ∀ a : Q, V a ≃ₗ[k] W a) (x : RepSpace k Q V)
    {a b : Q} (p : _root_.Quiver.Path a b) :
    (transport e x).evalPath p = (e b).toLinearMap ∘ₗ x.evalPath p ∘ₗ (e a).symm.toLinearMap := by
  induction p with
  | nil =>
    ext z
    simp
  | @cons c b q f ih =>
    rw [evalPath_cons, evalPath_cons, ih]
    ext z
    simp

private theorem pathEnd_repSpace_apply [DecidableEq Q]
    (x : TauCeti.RepSpace k Q V) {a b : Q} (p : _root_.Quiver.Path a b) (z : DirectSum Q V) :
    TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩ z =
      DirectSum.lof k Q V b (x.evalPath p (DirectSum.component k Q V a z)) := by
  have h := TauCeti.QuiverRep.pathEnd_mk_apply k Q x.toQuiverRep p z
  change TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩ z =
    DirectSum.lof k Q V b (TauCeti.QuiverRep.mapₗ k Q x.toQuiverRep p
      (DirectSum.component k Q V a z)) at h
  rw [h, TauCeti.RepSpace.mapₗ_toQuiverRep]; rfl

/-- Transport along vertexwise linear equivalences preserves `IsPosBurnsideSurjective`. -/
theorem isPosBurnsideSurjective_transport
    (e : ∀ a : Q, V a ≃ₗ[k] W a) {x : RepSpace k Q V}
    (hx : x.IsPosBurnsideSurjective) :
    (transport e x).IsPosBurnsideSurjective := by
  classical
  let E : DirectSum Q V ≃ₗ[k] DirectSum Q W :=
    { toFun := DirectSum.toModule k Q _ fun a ↦
        (DirectSum.lof k Q W a).comp (e a).toLinearMap
      invFun := DirectSum.toModule k Q _ fun a ↦
        (DirectSum.lof k Q V a).comp (e a).symm.toLinearMap
      map_add' := fun u₁ u₂ ↦ map_add _ u₁ u₂
      map_smul' := fun c u ↦ map_smul _ c u
      left_inv := fun u ↦ by
        induction u using DirectSum.induction_on with
        | zero => simp
        | of a v => rw [← DirectSum.lof_eq_of k]; simp
        | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂]
      right_inv := fun u ↦ by
        induction u using DirectSum.induction_on with
        | zero => simp
        | of a w => rw [← DirectSum.lof_eq_of k]; simp
        | add u₁ u₂ h₁ h₂ => simp [map_add, h₁, h₂] }
  let conj : Module.End k (DirectSum Q V) ≃ₗ[k] Module.End k (DirectSum Q W) :=
    { toFun := fun T ↦ E.toLinearMap ∘ₗ T ∘ₗ E.symm.toLinearMap
      invFun := fun T ↦ E.symm.toLinearMap ∘ₗ T ∘ₗ E.toLinearMap
      map_add' := fun T₁ T₂ ↦ LinearMap.ext fun w ↦ by simp [map_add]
      map_smul' := fun c T ↦ LinearMap.ext fun w ↦ by simp [map_smul]
      left_inv := fun T ↦ LinearMap.ext fun v ↦ by simp
      right_inv := fun T ↦ LinearMap.ext fun w ↦ by simp }
  have hconj : ∀ {a b : Q} (p : _root_.Quiver.Path a b),
      conj (TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩) =
        TauCeti.QuiverRep.pathEnd k Q (transport e x).toQuiverRep ⟨a, b, p⟩ := by
    intro a b p
    let T₁ : Module.End k (DirectSum Q V) :=
      TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩
    let T₂ : Module.End k (DirectSum Q W) :=
      TauCeti.QuiverRep.pathEnd k Q (transport e x).toQuiverRep ⟨a, b, p⟩
    refine LinearMap.ext fun z ↦ ?_
    change conj T₁ z = T₂ z
    induction z using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero]
    | of c w =>
      rw [← DirectSum.lof_eq_of k]
      change E (T₁ (E.symm (DirectSum.lof k Q W c w))) = T₂ (DirectSum.lof k Q W c w)
      have hEsym : E.symm (DirectSum.lof k Q W c w) =
          DirectSum.lof k Q V c ((e c).symm w) := by
        change DirectSum.toModule k Q _ _ (DirectSum.lof k Q W c w) = _
        rw [DirectSum.toModule_lof]; rfl
      rw [hEsym]
      have hL : E (T₁ (DirectSum.lof k Q V c ((e c).symm w))) =
          E (DirectSum.lof k Q V b (x.evalPath p
            (DirectSum.component k Q V a (DirectSum.lof k Q V c ((e c).symm w))))) :=
        congrArg E (pathEnd_repSpace_apply x p (DirectSum.lof k Q V c ((e c).symm w)))
      have hR : T₂ (DirectSum.lof k Q W c w) =
          DirectSum.lof k Q W b ((transport e x).evalPath p
            (DirectSum.component k Q W a (DirectSum.lof k Q W c w))) :=
        pathEnd_repSpace_apply (transport e x) p (DirectSum.lof k Q W c w)
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [evalPath_transport]
      by_cases hca : c = a
      · subst hca
        rw [DirectSum.component.lof_self, DirectSum.component.lof_self]
        change DirectSum.toModule k Q (DirectSum Q W) _ (DirectSum.lof k Q V b _) = _
        rw [DirectSum.toModule_lof]
        rfl
      · have hcomp0 : DirectSum.component k Q V a (DirectSum.lof k Q V c ((e c).symm w)) = 0 := by
          rw [DirectSum.component.of, dite_eq_right hca]
        have hcomp1 : DirectSum.component k Q W a (DirectSum.lof k Q W c w) = 0 := by
          rw [DirectSum.component.of, dite_eq_right hca]
        rw [hcomp0, hcomp1, map_zero, map_zero, map_zero, map_zero, map_zero]
    | add z₁ z₂ h₁ h₂ => rw [map_add, h₁, h₂, ← map_add]
  rw [isPosBurnsideSurjective_iff, eq_top_iff]
  intro T _
  have hpre : conj.symm T ∈ (Submodule.span k
      (Set.range fun p : Σ (a b : Q), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
        TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩) :
      Submodule k (Module.End k (DirectSum Q V))) := by
    rw [isPosBurnsideSurjective_iff] at hx
    rw [hx]; trivial
  have hT : T = conj (conj.symm T) := (conj.apply_symm_apply T).symm
  rw [hT]
  let J_W : Submodule k (Module.End k (DirectSum Q W)) := Submodule.span k
    (Set.range fun p : Σ (a b : Q), {q : _root_.Quiver.Path a b // 0 < q.length} ↦
      (TauCeti.QuiverRep.pathEnd k Q (transport e x).toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩ :
        Module.End k (DirectSum Q W)))
  change conj (conj.symm T) ∈ J_W
  refine Submodule.span_induction (p := fun U _ ↦ conj U ∈ J_W) ?_ ?_ ?_ ?_ hpre
  · rintro _ ⟨⟨a, b, q, hq⟩, rfl⟩
    have hq' := hconj q
    dsimp only
    exact hq' ▸ Submodule.subset_span ⟨⟨a, b, q, hq⟩, rfl⟩
  · rw [map_zero]; exact J_W.zero_mem
  · intro _ _ _ _ h₁ h₂; rw [map_add]; exact J_W.add_mem h₁ h₂
  · intro c _ _ h; rw [map_smul]; exact J_W.smul_mem c h

end Transport

end TauCeti.RepSpace

/-! ### 2. Unique-Bridge Contraction Lift -/

namespace Quiver

section ArrowContraction

universe u v w

private def castLinearMap {k : Type u} [Field k] {Q : Type v}
    (V : Q → Type*) [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    {a b : Q} (h : a = b) : V a →ₗ[k] V b where
  toFun z := cast (congrArg V h) z
  map_add' x y := by subst h; rfl
  map_smul' c x := by subst h; rfl

private def castPathSrc {Q : Type v} [Quiver.{w} Q] {a a' b : Q} (h : a = a')
    (p : Path a b) : Path a' b :=
  h ▸ p

private theorem castPathSrc_length {Q : Type v} [Quiver.{w} Q] {a a' b : Q} (h : a = a')
    (p : Path a b) : (castPathSrc h p).length = p.length := by
  subst h; rfl

private theorem evalPath_castPathSrc {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    {V : Q → Type*} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (x : TauCeti.RepSpace k Q V) {a a' b : Q} (h : a = a') (p : Path a b) :
    x.evalPath (castPathSrc h p) = (x.evalPath p) ∘ₗ castLinearMap V h.symm := by
  subst h; exact LinearMap.ext fun _ ↦ rfl

private def liftArrow {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (e₀ : u ⟶ v) {c b : ContractedQuiver u v} (f : c ⟶ b) : Path c.val b.val :=
  if hc : c.val = u then
    let f_Q : v ⟶ b.val :=
      cast (show (c ⟶ b) = (v ⟶ b.val) from ite_eq_left hc) f
    castPathSrc hc.symm (e₀.toPath.cons f_Q)
  else
    let f_Q : c.val ⟶ b.val :=
      cast (show (c ⟶ b) = (c.val ⟶ b.val) from ite_eq_right hc) f
    f_Q.toPath

private theorem liftArrow_length_pos {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (e₀ : u ⟶ v) {c b : ContractedQuiver u v} (f : c ⟶ b) :
    0 < (liftArrow e₀ f).length := by
  dsimp only [liftArrow]
  split_ifs
  · rw [castPathSrc_length]; simp
  · simp

private def liftPath {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (e₀ : u ⟶ v) : ∀ {a b : ContractedQuiver u v}, Path a b → Path a.val b.val
  | _, _, .nil => Path.nil
  | _, _, .cons q f => (liftPath e₀ q).comp (liftArrow e₀ f)

private theorem liftPath_nil {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (e₀ : u ⟶ v) (a : ContractedQuiver u v) :
    liftPath e₀ (.nil : Path a a) = Path.nil := by
  simp [liftPath]

private theorem liftPath_cons {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (e₀ : u ⟶ v) {a b c : ContractedQuiver u v} (q : Path a b) (f : b ⟶ c) :
    liftPath e₀ (q.cons f) = (liftPath e₀ q).comp (liftArrow e₀ f) := by
  simp [liftPath]

private theorem liftPath_length_pos {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (e₀ : u ⟶ v) {a b : ContractedQuiver u v} (q : Path a b) (hq : 0 < q.length) :
    0 < (liftPath e₀ q).length := by
  cases q with
  | nil => simp at hq
  | cons q f =>
    rw [liftPath_cons, Path.length_comp]
    exact Nat.add_pos_right _ (liftArrow_length_pos e₀ f)

private def liftFromV {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q} (huv : u ≠ v)
    (e₀ : u ⟶ v) : ∀ {b : ContractedQuiver u v} (q : Path (⟨u, huv⟩ : ContractedQuiver u v) b),
      0 < q.length → Path v b.val
  | _, .nil, hq => False.elim (Nat.lt_irrefl 0 hq)
  | b, .cons .nil f, _ =>
    let f_Q : v ⟶ b.val :=
      cast (show ((⟨u, huv⟩ : ContractedQuiver u v) ⟶ b) = (v ⟶ b.val) from ite_eq_left rfl) f
    f_Q.toPath
  | _, .cons (.cons q f₀) f, _ =>
    (liftFromV huv e₀ (q.cons f₀) (by simp)).comp (liftArrow e₀ f)

private theorem liftFromV_singleton {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (huv : u ≠ v) (e₀ : u ⟶ v) {b : ContractedQuiver u v}
    (f : (⟨u, huv⟩ : ContractedQuiver u v) ⟶ b) (hq : 0 < (Path.nil.cons f).length) :
    liftFromV huv e₀ (Path.nil.cons f) hq =
      (cast (show ((⟨u, huv⟩ : ContractedQuiver u v) ⟶ b) = (v ⟶ b.val) from
        ite_eq_left rfl) f).toPath := by
  simp [liftFromV]

private theorem liftFromV_cons_cons {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (huv : u ≠ v) (e₀ : u ⟶ v) {b c d : ContractedQuiver u v}
    (q : Path (⟨u, huv⟩ : ContractedQuiver u v) b) (f₀ : b ⟶ c) (f : c ⟶ d)
    (hq : 0 < ((q.cons f₀).cons f).length) :
    liftFromV huv e₀ ((q.cons f₀).cons f) hq =
      (liftFromV huv e₀ (q.cons f₀) (by simp)).comp (liftArrow e₀ f) := by
  simp [liftFromV]

private theorem liftFromV_length_pos {Q : Type v} [Quiver.{w} Q] [DecidableEq Q] {u v : Q}
    (huv : u ≠ v) (e₀ : u ⟶ v) {b : ContractedQuiver u v}
    (q : Path (⟨u, huv⟩ : ContractedQuiver u v) b) (hq : 0 < q.length) :
    0 < (liftFromV huv e₀ q hq).length := by
  cases q with
  | nil => simp at hq
  | cons q f =>
    cases q with
    | nil => rw [liftFromV_singleton]; simp
    | cons q' f₀ =>
      rw [liftFromV_cons_cons, Path.length_comp]
      exact Nat.add_pos_right _ (liftArrow_length_pos e₀ f)

private theorem pathEnd_repSpace_apply_Q {k : Type u} [Field k] {Q : Type v} [Quiver.{w} Q]
    [DecidableEq Q] {V : Q → Type u} [∀ a, AddCommGroup (V a)] [∀ a, Module k (V a)]
    (x : TauCeti.RepSpace k Q V) {a b : Q} (p : Path a b) (z : DirectSum Q V) :
    TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩ z =
      DirectSum.lof k Q V b (x.evalPath p (DirectSum.component k Q V a z)) := by
  have h := TauCeti.QuiverRep.pathEnd_mk_apply k Q x.toQuiverRep p z
  change TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩ z =
    DirectSum.lof k Q V b (TauCeti.QuiverRep.mapₗ k Q x.toQuiverRep p
      (DirectSum.component k Q V a z)) at h
  rw [h, TauCeti.RepSpace.mapₗ_toQuiverRep]; rfl

/-- **Unique-bridge contraction lift**: if `u ≠ v` are distinct vertices with `d u = d v`, a unique
arrow `u ⟶ v`, no other outgoing arrows from `u`, and no other incoming arrows into `v`, then any
positively Burnside-surjective representation on `Quiver.ContractedQuiver u v` lifts to a
positively Burnside-surjective representation of dimension vector `d` on `Q` over any field `k`. -/
theorem exists_posBurnside_arrowContraction (k : Type u) [Field k]
    {Q : Type v} [Quiver.{w} Q] [Finite Q] [DecidableEq Q] [∀ a b : Q, Fintype (a ⟶ b)]
    {u v : Q} (huv : u ≠ v) (d : Q → ℕ) (hduv : d u = d v)
    (he0 : Fintype.card (u ⟶ v) = 1)
    (hout_u : ∀ b : Q, b ≠ v → Fintype.card (u ⟶ b) = 0)
    (hin_v : ∀ a : Q, a ≠ u → Fintype.card (a ⟶ v) = 0)
    (x' : TauCeti.RepSpace k (ContractedQuiver u v) (fun c ↦ Fin (d c.val) → k))
    (hx' : x'.IsPosBurnsideSurjective) :
    ∃ x : TauCeti.RepSpace k Q (fun a ↦ Fin (d a) → k),
      x.IsPosBurnsideSurjective := by
  classical
  let _ : Fintype Q := Fintype.ofFinite Q
  let C := ContractedQuiver u v
  let s : C := ⟨u, huv⟩
  let V : Q → Type u := fun a ↦ Fin (d a) → k
  let V' : C → Type u := fun c ↦ V c.val
  let e₀ : u ⟶ v := (Fintype.card_eq_one_iff.mp he0).choose
  let isoUV : V u ≃ₗ[k] V v :=
    { toFun := fun f r ↦ f (Fin.cast hduv.symm r)
      invFun := fun g r ↦ g (Fin.cast hduv r)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let x : TauCeti.RepSpace k Q V := fun a b e ↦
    if ha : a = u then
      if hb : b = v then
        castLinearMap V hb.symm ∘ₗ isoUV.toLinearMap ∘ₗ castLinearMap V ha
      else False.elim ((Fintype.card_eq_zero_iff.mp (hout_u b hb)).false (ha ▸ e))
    else if hb : b = v then
      False.elim ((Fintype.card_eq_zero_iff.mp (hin_v a ha)).false (hb ▸ e))
    else if hav : a = v then
      let f' : s ⟶ (⟨b, hb⟩ : C) :=
        cast (show (v ⟶ b) = (s ⟶ (⟨b, hb⟩ : C)) from (ite_eq_left rfl).symm) (hav ▸ e)
      x' s (⟨b, hb⟩ : C) f' ∘ₗ isoUV.symm.toLinearMap ∘ₗ castLinearMap V hav
    else
      let f' : (⟨a, hav⟩ : C) ⟶ (⟨b, hb⟩ : C) :=
        cast (show (a ⟶ b) = ((⟨a, hav⟩ : C) ⟶ (⟨b, hb⟩ : C)) from (ite_eq_right ha).symm) e
      x' (⟨a, hav⟩ : C) (⟨b, hb⟩ : C) f'
  refine ⟨x, ?_⟩
  have hxe₀ : x u v e₀ = isoUV.toLinearMap := by
    dsimp only [x]
    rw [dite_eq_left rfl, dite_eq_left rfl]
    exact LinearMap.ext fun _ ↦ rfl
  have hx_v : ∀ (b : Q) (hb : b ≠ v) (f : s ⟶ (⟨b, hb⟩ : C)),
      let f_Q : v ⟶ b := cast (show (s ⟶ (⟨b, hb⟩ : C)) = (v ⟶ b) from ite_eq_left rfl) f
      x v b f_Q = x' s (⟨b, hb⟩ : C) f ∘ₗ isoUV.symm.toLinearMap := by
    intro b hb f f_Q
    dsimp only [x]
    rw [dite_eq_right huv.symm, dite_eq_right hb, dite_eq_left rfl]
    refine LinearMap.ext fun z ↦ ?_
    change x' s ⟨b, hb⟩ (cast _ (cast _ f)) (isoUV.symm (castLinearMap (k := k) V rfl z)) =
      x' s ⟨b, hb⟩ f (isoUV.symm z)
    rw [cast_cast, cast_eq]
    rfl
  have hx_other : ∀ {a b : Q} (ha : a ≠ u) (hav : a ≠ v) (hb : b ≠ v)
      (f : (⟨a, hav⟩ : C) ⟶ (⟨b, hb⟩ : C)),
      let f_Q : a ⟶ b :=
        cast (show ((⟨a, hav⟩ : C) ⟶ (⟨b, hb⟩ : C)) = (a ⟶ b) from ite_eq_right ha) f
      x a b f_Q = x' (⟨a, hav⟩ : C) (⟨b, hb⟩ : C) f := by
    intro a b ha hav hb f f_Q
    dsimp only [x]
    rw [dite_eq_right ha, dite_eq_right hb, dite_eq_right hav]
    change x' ⟨a, hav⟩ ⟨b, hb⟩ (cast _ (cast _ f)) = x' ⟨a, hav⟩ ⟨b, hb⟩ f
    rw [cast_cast, cast_eq]
  have heval_liftArrow : ∀ {c b : C} (f : c ⟶ b), x.evalPath (liftArrow e₀ f) = x' c b f := by
    intro c b f
    dsimp only [liftArrow]
    by_cases hc : c.val = u
    · rw [dite_eq_left hc, evalPath_castPathSrc, TauCeti.RepSpace.evalPath_cons,
        TauCeti.RepSpace.evalPath_toPath, hxe₀]
      have hx'cb : x v b.val (cast (show (c ⟶ b) = (v ⟶ b.val) from ite_eq_left hc) f) =
          x' s (⟨b.val, b.ne_tgt⟩ : C)
            (cast (show (c ⟶ b) = (s ⟶ (⟨b.val, b.ne_tgt⟩ : C)) from by
              change (if c.val = u then (v ⟶ b.val) else (c.val ⟶ b.val)) =
                if u = u then (v ⟶ b.val) else (u ⟶ b.val)
              rw [ite_eq_left hc, ite_eq_left rfl]) f) ∘ₗ isoUV.symm.toLinearMap := by
        have h := hx_v b.val b.ne_tgt
          (cast (show (c ⟶ b) = (s ⟶ (⟨b.val, b.ne_tgt⟩ : C)) from by
            change (if c.val = u then (v ⟶ b.val) else (c.val ⟶ b.val)) =
              if u = u then (v ⟶ b.val) else (u ⟶ b.val)
            rw [ite_eq_left hc, ite_eq_left rfl]) f)
        rwa [cast_cast] at h
      refine LinearMap.ext fun w ↦ ?_
      rw [LinearMap.coe_comp, LinearMap.coe_comp, Function.comp_apply, Function.comp_apply, hx'cb]
      have hc_eq : c = s := ContractedQuiver.ext hc
      subst hc_eq
      change (x' s b (cast _ f)) (isoUV.symm (isoUV (castLinearMap (k := k) V _ w))) =
        x' s b f w
      rw [cast_eq]
      change (x' s b f) (isoUV.symm (isoUV w)) = x' s b f w
      rw [isoUV.symm_apply_apply]
    · rw [dite_eq_right hc, TauCeti.RepSpace.evalPath_toPath]
      have h := hx_other hc c.ne_tgt b.ne_tgt
        (cast (show (c ⟶ b) = ((⟨c.val, c.ne_tgt⟩ : C) ⟶ (⟨b.val, b.ne_tgt⟩ : C)) from rfl) f)
      rwa [cast_cast] at h
  have heval_liftPath : ∀ {a b : C} (q : Path a b), x.evalPath (liftPath e₀ q) = x'.evalPath q := by
    intro a b q
    induction q with
    | nil => rw [liftPath_nil]; rfl
    | @cons c b q f ih =>
      rw [liftPath_cons, TauCeti.RepSpace.evalPath_comp, ih, heval_liftArrow,
        TauCeti.RepSpace.evalPath_cons]
  have heval_liftFromV : ∀ {b : C} (q : Path s b) (hq : 0 < q.length),
      x.evalPath (liftFromV huv e₀ q hq) = x'.evalPath q ∘ₗ isoUV.symm.toLinearMap := by
    intro b q hq
    induction q with
    | nil => simp at hq
    | @cons c b q f ih =>
      cases q with
      | nil =>
        rw [liftFromV_singleton, TauCeti.RepSpace.evalPath_toPath, TauCeti.RepSpace.evalPath_cons,
          TauCeti.RepSpace.evalPath_nil, LinearMap.comp_id]
        have h := hx_v b.val b.ne_tgt
          (cast (show (s ⟶ b) = (s ⟶ ⟨b.val, b.ne_tgt⟩) from rfl) f)
        rwa [cast_cast] at h
      | cons q' f₀ =>
        rw [liftFromV_cons_cons, TauCeti.RepSpace.evalPath_comp, ih (by simp), heval_liftArrow]
        simp only [TauCeti.RepSpace.evalPath_cons, LinearMap.comp_assoc]
  let W_C := DirectSum C V'
  let inlM : W_C →ₗ[k] W_C × V v := LinearMap.inl k W_C (V v)
  let inrM : V v →ₗ[k] W_C × V v := LinearMap.inr k W_C (V v)
  let fstM : W_C × V v →ₗ[k] W_C := LinearMap.fst k W_C (V v)
  let sndM : W_C × V v →ₗ[k] V v := LinearMap.snd k W_C (V v)
  let splitTo : DirectSum Q V →ₗ[k] W_C × V v :=
    DirectSum.toModule k Q (W_C × V v) fun a ↦
      if ha : a = v then inrM ∘ₗ castLinearMap (k := k) V ha
      else inlM ∘ₗ DirectSum.lof k C V' ⟨a, ha⟩
  let liftC : W_C →ₗ[k] DirectSum Q V :=
    DirectSum.toModule k C (DirectSum Q V) fun c ↦ DirectSum.lof k Q V c.val
  let splitInv : W_C × V v →ₗ[k] DirectSum Q V :=
    liftC ∘ₗ fstM + DirectSum.lof k Q V v ∘ₗ sndM
  have hto_C : ∀ (c : C) (z : V' c), splitTo (DirectSum.lof k Q V c.val z) =
      (DirectSum.lof k C V' c z, 0) := fun c z ↦ by
    change DirectSum.toModule k Q (W_C × V v) _ (DirectSum.lof k Q V c.val z) = _
    rw [DirectSum.toModule_lof, dite_eq_right c.ne_tgt]
    rfl
  have hto_v : ∀ (z : V v), splitTo (DirectSum.lof k Q V v z) = (0, z) := fun z ↦ by
    change DirectSum.toModule k Q (W_C × V v) _ (DirectSum.lof k Q V v z) = _
    rw [DirectSum.toModule_lof, dite_eq_left rfl]
    rfl
  let splitEquiv : DirectSum Q V ≃ₗ[k] W_C × V v :=
    { toFun := splitTo
      invFun := splitInv
      map_add' := splitTo.map_add
      map_smul' := splitTo.map_smul
      left_inv := fun z ↦ by
        induction z using DirectSum.induction_on with
        | zero => simp
        | of a y =>
          rw [← DirectSum.lof_eq_of k]
          by_cases hav : a = v
          · subst hav; rw [hto_v]
            change liftC 0 + DirectSum.lof k Q V a y = _
            rw [map_zero, zero_add]
          · rw [hto_C ⟨a, hav⟩ y]
            change liftC (DirectSum.lof k C V' ⟨a, hav⟩ y) + DirectSum.lof k Q V v 0 = _
            rw [map_zero, add_zero]
            change DirectSum.toModule k C (DirectSum Q V) _ (DirectSum.lof k C V' ⟨a, hav⟩ y) = _
            rw [DirectSum.toModule_lof]
        | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
      right_inv := fun ⟨w, y⟩ ↦ by
        change splitTo (liftC w + DirectSum.lof k Q V v y) = (w, y)
        rw [map_add, hto_v]
        suffices h : splitTo (liftC w) = (w, 0) by
          rw [h]
          exact Prod.ext (add_zero w) (zero_add y)
        induction w using DirectSum.induction_on with
        | zero => rw [map_zero, map_zero]; rfl
        | of c z =>
          rw [← DirectSum.lof_eq_of k]
          change splitTo (DirectSum.toModule k C (DirectSum Q V) _
            (DirectSum.lof k C V' c z)) = _
          rw [DirectSum.toModule_lof, hto_C c z]
        | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂, Prod.mk_add_mk, add_zero] }
  have hsplit_lof_C : ∀ (c : C) (z : V' c),
      splitEquiv (DirectSum.lof k Q V c.val z) = (DirectSum.lof k C V' c z, 0) := hto_C
  have hsplit_lof_v : ∀ (z : V v),
      splitEquiv (DirectSum.lof k Q V v z) = (0, z) := hto_v
  have hsplitSymm_at_C : ∀ (w : W_C) (y : V v) (a : C),
      DirectSum.component k Q V a.val (splitEquiv.symm (w, y)) = w a := by
    intro w y a
    change DirectSum.component k Q V a.val (liftC w + DirectSum.lof k Q V v y) = w a
    rw [map_add, DirectSum.component.of, dite_eq_right a.ne_tgt.symm, add_zero]
    induction w using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, DirectSum.zero_apply]
    | of c z =>
      rw [← DirectSum.lof_eq_of k]
      change DirectSum.component k Q V a.val
          (DirectSum.toModule k C (DirectSum Q V) _ (DirectSum.lof k C V' c z)) =
        (DirectSum.lof k C V' c z) a
      rw [DirectSum.toModule_lof, DirectSum.component.of, DirectSum.lof_eq_of]
      by_cases hca : c = a
      · subst hca; rw [dite_eq_left rfl, DirectSum.of_eq_same]
      · rw [dite_eq_right fun h ↦ hca (ContractedQuiver.ext h),
          DirectSum.of_eq_of_ne c a _ (fun h ↦ hca h.symm)]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂, DirectSum.add_apply]
  have hsplitSymm_at_v : ∀ (w : W_C) (y : V v),
      DirectSum.component k Q V v (splitEquiv.symm (w, y)) = y := by
    intro w y
    change DirectSum.component k Q V v (liftC w + DirectSum.lof k Q V v y) = y
    rw [map_add, DirectSum.component.lof_self]
    have hwv : DirectSum.component k Q V v (liftC w) = 0 := by
      induction w using DirectSum.induction_on with
      | zero => rw [map_zero, map_zero]
      | of c z =>
        rw [← DirectSum.lof_eq_of k]
        change DirectSum.component k Q V v
          (DirectSum.toModule k C (DirectSum Q V) _ (DirectSum.lof k C V' c z)) = 0
        rw [DirectSum.toModule_lof, DirectSum.component.of, dite_eq_right c.ne_tgt]
      | add w₁ w₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, add_zero]
    rw [hwv, zero_add]
  let conj : Module.End k (DirectSum Q V) ≃ₗ[k] Module.End k (W_C × V v) :=
    { toFun := fun T ↦ splitEquiv.toLinearMap ∘ₗ T ∘ₗ splitEquiv.symm.toLinearMap
      invFun := fun T ↦ splitEquiv.symm.toLinearMap ∘ₗ T ∘ₗ splitEquiv.toLinearMap
      map_add' := fun T₁ T₂ ↦ LinearMap.ext fun p ↦ by simp [map_add]
      map_smul' := fun c T ↦ LinearMap.ext fun p ↦ by simp [map_smul]
      left_inv := fun T ↦ LinearMap.ext fun z ↦ by simp
      right_inv := fun T ↦ LinearMap.ext fun p ↦ by simp }
  let J : Submodule k (Module.End k (W_C × V v)) := Submodule.span k
    (Set.range fun p : Σ (a b : Q), {q : Path a b // 0 < q.length} ↦
      conj (TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩))
  have hpath_mem : ∀ {a b : Q} (p : Path a b), 0 < p.length →
      conj (TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, p⟩) ∈ J := fun {a b} p hp ↦
    Submodule.subset_span ⟨⟨a, b, p, hp⟩, rfl⟩
  let B1 : Module.End k W_C →ₗ[k] Module.End k (W_C × V v) :=
    { toFun := fun A ↦ inlM ∘ₗ A ∘ₗ fstM
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun p ↦ by simp [inlM, fstM]
      map_smul' := fun c A ↦ LinearMap.ext fun p ↦ by simp [inlM, fstM] }
  let B2 : Module.End k W_C →ₗ[k] Module.End k (W_C × V v) :=
    { toFun := fun A ↦
        inlM ∘ₗ A ∘ₗ DirectSum.lof k C V' s ∘ₗ isoUV.symm.toLinearMap ∘ₗ sndM
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun p ↦ by simp [inlM, sndM]
      map_smul' := fun c A ↦ LinearMap.ext fun p ↦ by simp [inlM, sndM] }
  let B3 : Module.End k W_C →ₗ[k] Module.End k (W_C × V v) :=
    { toFun := fun A ↦
        inrM ∘ₗ isoUV.toLinearMap ∘ₗ DirectSum.component k C V' s ∘ₗ A ∘ₗ fstM
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun p ↦ by simp [inrM, fstM, map_add]
      map_smul' := fun c A ↦ LinearMap.ext fun p ↦ by simp [inrM, fstM, map_smul] }
  let B4 : Module.End k W_C →ₗ[k] Module.End k (W_C × V v) :=
    { toFun := fun A ↦
        inrM ∘ₗ isoUV.toLinearMap ∘ₗ DirectSum.component k C V' s ∘ₗ A ∘ₗ
          DirectSum.lof k C V' s ∘ₗ isoUV.symm.toLinearMap ∘ₗ sndM
      map_add' := fun A₁ A₂ ↦ LinearMap.ext fun p ↦ by simp [inrM, sndM, map_add]
      map_smul' := fun c A ↦ LinearMap.ext fun p ↦ by simp [inrM, sndM, map_smul] }
  have hB1_gen : ∀ {a b : C} (q : Path a b) (hq : 0 < q.length),
      B1 (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩) ∈ J := by
    intro a b q hq
    let T_C : Module.End k W_C := TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩
    let T_Q : Module.End k (DirectSum Q V) :=
      TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a.val, b.val, liftPath e₀ q⟩
    have heq : B1 T_C = conj T_Q := by
      refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
      change inlM (T_C w) = splitEquiv (T_Q (splitEquiv.symm (w, y)))
      have hL : inlM (T_C w) = inlM (DirectSum.lof k C V' b
          (x'.evalPath q (DirectSum.component k C V' a w))) :=
        congrArg inlM (pathEnd_repSpace_apply_Q x' q w)
      have hR : splitEquiv (T_Q (splitEquiv.symm (w, y))) = splitEquiv (DirectSum.lof k Q V b.val
          (x.evalPath (liftPath e₀ q)
            (DirectSum.component k Q V a.val (splitEquiv.symm (w, y))))) :=
        congrArg splitEquiv (pathEnd_repSpace_apply_Q x (liftPath e₀ q) (splitEquiv.symm (w, y)))
      refine hL.trans (Eq.trans ?_ hR.symm)
      rw [hsplitSymm_at_C, heval_liftPath q]
      exact (hsplit_lof_C b _).symm
    rw [heq]
    exact hpath_mem (liftPath e₀ q) (liftPath_length_pos e₀ q hq)
  have hB2_gen : ∀ {a b : C} (q : Path a b) (hq : 0 < q.length),
      B2 (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩) ∈ J := by
    intro a b q hq
    by_cases has : a = s
    · subst has
      let T_C : Module.End k W_C := TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨s, b, q⟩
      let T_Q : Module.End k (DirectSum Q V) :=
        TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨v, b.val, liftFromV huv e₀ q hq⟩
      have heq : B2 T_C = conj T_Q := by
        refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
        change inlM (T_C (DirectSum.lof k C V' s (isoUV.symm y))) =
          splitEquiv (T_Q (splitEquiv.symm (w, y)))
        have hL : inlM (T_C (DirectSum.lof k C V' s (isoUV.symm y))) =
            inlM (DirectSum.lof k C V' b (x'.evalPath q (DirectSum.component k C V' s
              (DirectSum.lof k C V' s (isoUV.symm y))))) :=
          congrArg inlM (pathEnd_repSpace_apply_Q x' q (DirectSum.lof k C V' s (isoUV.symm y)))
        have hR : splitEquiv (T_Q (splitEquiv.symm (w, y))) = splitEquiv (DirectSum.lof k Q V b.val
            (x.evalPath (liftFromV huv e₀ q hq)
              (DirectSum.component k Q V v (splitEquiv.symm (w, y))))) :=
          congrArg splitEquiv (pathEnd_repSpace_apply_Q x (liftFromV huv e₀ q hq)
            (splitEquiv.symm (w, y)))
        refine hL.trans (Eq.trans ?_ hR.symm)
        rw [DirectSum.component.lof_self, hsplitSymm_at_v, heval_liftFromV q hq]
        exact (hsplit_lof_C b _).symm
      rw [heq]
      exact hpath_mem (liftFromV huv e₀ q hq) (liftFromV_length_pos huv e₀ q hq)
    · have hzero : B2 (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩) = 0 := by
        refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
        let T_C : Module.End k W_C := TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩
        change inlM (T_C (DirectSum.lof k C V' s (isoUV.symm y))) = 0
        have hL : inlM (T_C (DirectSum.lof k C V' s (isoUV.symm y))) =
            inlM (DirectSum.lof k C V' b (x'.evalPath q (DirectSum.component k C V' a
              (DirectSum.lof k C V' s (isoUV.symm y))))) :=
          congrArg inlM (pathEnd_repSpace_apply_Q x' q (DirectSum.lof k C V' s (isoUV.symm y)))
        refine hL.trans ?_
        have hcomp0 : DirectSum.component k C V' a
            (DirectSum.lof k C V' s (isoUV.symm y)) = 0 := by
          rw [DirectSum.component.of, dite_eq_right (fun h ↦ has h.symm)]
        rw [hcomp0, map_zero, map_zero, map_zero]
      rw [hzero]
      exact J.zero_mem
  have hB3_gen : ∀ {a b : C} (q : Path a b) (hq : 0 < q.length),
      B3 (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩) ∈ J := by
    intro a b q hq
    by_cases hbs : b = s
    · subst hbs
      let p : Path a.val v := (liftPath e₀ q).cons e₀
      have hp : 0 < p.length := by simp [p]
      let T_C : Module.End k W_C := TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, s, q⟩
      let T_Q : Module.End k (DirectSum Q V) :=
        TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a.val, v, p⟩
      have heq : B3 T_C = conj T_Q := by
        refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
        change inrM (isoUV (DirectSum.component k C V' s (T_C w))) =
          splitEquiv (T_Q (splitEquiv.symm (w, y)))
        have hL : inrM (isoUV (DirectSum.component k C V' s (T_C w))) =
            inrM (isoUV (DirectSum.component k C V' s (DirectSum.lof k C V' s
              (x'.evalPath q (DirectSum.component k C V' a w))))) :=
          congrArg (fun u ↦ inrM (isoUV (DirectSum.component k C V' s u)))
            (pathEnd_repSpace_apply_Q x' q w)
        have hR : splitEquiv (T_Q (splitEquiv.symm (w, y))) = splitEquiv (DirectSum.lof k Q V v
            (x.evalPath p (DirectSum.component k Q V a.val (splitEquiv.symm (w, y))))) :=
          congrArg splitEquiv (pathEnd_repSpace_apply_Q x p (splitEquiv.symm (w, y)))
        refine hL.trans (Eq.trans ?_ hR.symm)
        rw [DirectSum.component.lof_self, hsplitSymm_at_C,
          show p = (liftPath e₀ q).cons e₀ from rfl,
          TauCeti.RepSpace.evalPath_cons, hxe₀, heval_liftPath q]
        exact (hsplit_lof_v _).symm
      rw [heq]
      exact hpath_mem p hp
    · have hzero : B3 (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩) = 0 := by
        refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
        let T_C : Module.End k W_C := TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩
        change inrM (isoUV (DirectSum.component k C V' s (T_C w))) = 0
        have hL : inrM (isoUV (DirectSum.component k C V' s (T_C w))) =
            inrM (isoUV (DirectSum.component k C V' s (DirectSum.lof k C V' b
              (x'.evalPath q (DirectSum.component k C V' a w))))) :=
          congrArg (fun u ↦ inrM (isoUV (DirectSum.component k C V' s u)))
            (pathEnd_repSpace_apply_Q x' q w)
        refine hL.trans ?_
        have hcomp0 : ∀ z : V' b,
            DirectSum.component k C V' s (DirectSum.lof k C V' b z) = 0 := fun z ↦ by
          rw [DirectSum.component.of, dite_eq_right hbs]
        rw [hcomp0, map_zero, map_zero]
      rw [hzero]
      exact J.zero_mem
  have hB4_gen : ∀ {a b : C} (q : Path a b) (hq : 0 < q.length),
      B4 (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩) ∈ J := by
    intro a b q hq
    by_cases has : a = s
    · subst has
      by_cases hbs : b = s
      · subst hbs
        let p : Path v v := (liftFromV huv e₀ q hq).cons e₀
        have hp : 0 < p.length := by simp [p]
        let T_C : Module.End k W_C := TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨s, s, q⟩
        let T_Q : Module.End k (DirectSum Q V) :=
          TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨v, v, p⟩
        have heq : B4 T_C = conj T_Q := by
          refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
          change inrM (isoUV (DirectSum.component k C V' s
              (T_C (DirectSum.lof k C V' s (isoUV.symm y))))) =
            splitEquiv (T_Q (splitEquiv.symm (w, y)))
          have hL : inrM (isoUV (DirectSum.component k C V' s
                (T_C (DirectSum.lof k C V' s (isoUV.symm y))))) =
              inrM (isoUV (DirectSum.component k C V' s (DirectSum.lof k C V' s
                (x'.evalPath q (DirectSum.component k C V' s
                  (DirectSum.lof k C V' s (isoUV.symm y))))))) :=
            congrArg (fun u ↦ inrM (isoUV (DirectSum.component k C V' s u)))
              (pathEnd_repSpace_apply_Q x' q (DirectSum.lof k C V' s (isoUV.symm y)))
          have hR : splitEquiv (T_Q (splitEquiv.symm (w, y))) = splitEquiv (DirectSum.lof k Q V v
              (x.evalPath p (DirectSum.component k Q V v (splitEquiv.symm (w, y))))) :=
            congrArg splitEquiv (pathEnd_repSpace_apply_Q x p (splitEquiv.symm (w, y)))
          refine hL.trans (Eq.trans ?_ hR.symm)
          rw [DirectSum.component.lof_self, DirectSum.component.lof_self, hsplitSymm_at_v,
            show p = (liftFromV huv e₀ q hq).cons e₀ from rfl,
            TauCeti.RepSpace.evalPath_cons, hxe₀, heval_liftFromV q hq]
          exact (hsplit_lof_v _).symm
        rw [heq]
        exact hpath_mem p hp
      · have hzero : B4 (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨s, b, q⟩) = 0 := by
          refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
          let T_C : Module.End k W_C := TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨s, b, q⟩
          change inrM (isoUV (DirectSum.component k C V' s
              (T_C (DirectSum.lof k C V' s (isoUV.symm y))))) = 0
          have hL : inrM (isoUV (DirectSum.component k C V' s
                (T_C (DirectSum.lof k C V' s (isoUV.symm y))))) =
              inrM (isoUV (DirectSum.component k C V' s (DirectSum.lof k C V' b
                (x'.evalPath q (DirectSum.component k C V' s
                  (DirectSum.lof k C V' s (isoUV.symm y))))))) :=
            congrArg (fun u ↦ inrM (isoUV (DirectSum.component k C V' s u)))
              (pathEnd_repSpace_apply_Q x' q (DirectSum.lof k C V' s (isoUV.symm y)))
          refine hL.trans ?_
          have hcomp0 : ∀ z : V' b,
              DirectSum.component k C V' s (DirectSum.lof k C V' b z) = 0 := fun z ↦ by
            rw [DirectSum.component.of, dite_eq_right hbs]
          rw [hcomp0, map_zero, map_zero]
        rw [hzero]
        exact J.zero_mem
    · have hzero : B4 (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩) = 0 := by
        refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
        let T_C : Module.End k W_C := TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩
        change inrM (isoUV (DirectSum.component k C V' s
            (T_C (DirectSum.lof k C V' s (isoUV.symm y))))) = 0
        have hL : inrM (isoUV (DirectSum.component k C V' s
              (T_C (DirectSum.lof k C V' s (isoUV.symm y))))) =
            inrM (isoUV (DirectSum.component k C V' s (DirectSum.lof k C V' b
              (x'.evalPath q (DirectSum.component k C V' a
                (DirectSum.lof k C V' s (isoUV.symm y))))))) :=
          congrArg (fun u ↦ inrM (isoUV (DirectSum.component k C V' s u)))
            (pathEnd_repSpace_apply_Q x' q (DirectSum.lof k C V' s (isoUV.symm y)))
        refine hL.trans ?_
        have hcomp0 : DirectSum.component k C V' a
            (DirectSum.lof k C V' s (isoUV.symm y)) = 0 := by
          rw [DirectSum.component.of, dite_eq_right (fun h ↦ has h.symm)]
        rw [hcomp0, map_zero, map_zero, map_zero, map_zero, map_zero]
      rw [hzero]
      exact J.zero_mem
  have hB_mem : ∀ (B : Module.End k W_C →ₗ[k] Module.End k (W_C × V v)),
      (∀ {a b : C} (q : Path a b) (hq : 0 < q.length),
        B (TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨a, b, q⟩) ∈ J) →
      ∀ A : Module.End k W_C, B A ∈ J := by
    intro B hBgen A
    rw [TauCeti.RepSpace.isPosBurnsideSurjective_iff] at hx'
    have hA : A ∈ (Submodule.span k
        (Set.range fun p : Σ (a b : C), {q : Path a b // 0 < q.length} ↦
          TauCeti.QuiverRep.pathEnd k C x'.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩) :
        Submodule k (Module.End k W_C)) := by
      rw [hx']; trivial
    refine Submodule.span_induction (p := fun U _ ↦ B U ∈ J) ?_ ?_ ?_ ?_ hA
    · rintro _ ⟨⟨a, b, q, hq⟩, rfl⟩
      exact hBgen q hq
    · rw [map_zero]; exact J.zero_mem
    · intro _ _ _ _ h₁ h₂; rw [map_add]; exact J.add_mem h₁ h₂
    · intro c _ _ h; rw [map_smul]; exact J.smul_mem c h
  rw [TauCeti.RepSpace.isPosBurnsideSurjective_iff, eq_top_iff]
  intro T _
  let T' : Module.End k (W_C × V v) := conj T
  let A₁ : Module.End k W_C := fstM ∘ₗ T' ∘ₗ inlM
  let A₂ : Module.End k W_C :=
    fstM ∘ₗ T' ∘ₗ inrM ∘ₗ isoUV.toLinearMap ∘ₗ DirectSum.component k C V' s
  let A₃ : Module.End k W_C :=
    DirectSum.lof k C V' s ∘ₗ isoUV.symm.toLinearMap ∘ₗ sndM ∘ₗ T' ∘ₗ inlM
  let A₄ : Module.End k W_C :=
    DirectSum.lof k C V' s ∘ₗ isoUV.symm.toLinearMap ∘ₗ sndM ∘ₗ T' ∘ₗ inrM ∘ₗ
      isoUV.toLinearMap ∘ₗ DirectSum.component k C V' s
  have hT'_eq : T' = B1 A₁ + B2 A₂ + B3 A₃ + B4 A₄ := by
    refine LinearMap.ext fun ⟨w, y⟩ ↦ ?_
    have hw : (w, y) = inlM w + inrM y := Prod.ext (add_zero w).symm (zero_add y).symm
    have hB1 : B1 A₁ (w, y) = ((T' (w, 0)).1, 0) := rfl
    have hB2 : B2 A₂ (w, y) = ((T' (0, y)).1, 0) := by
      change ((T' (0, isoUV (DirectSum.component k C V' s
          (DirectSum.lof k C V' s (isoUV.symm y))))).1, 0) = ((T' (0, y)).1, 0)
      rw [DirectSum.component.lof_self, isoUV.apply_symm_apply]
    have hB3 : B3 A₃ (w, y) = (0, (T' (w, 0)).2) := by
      change (0, isoUV (DirectSum.component k C V' s
          (DirectSum.lof k C V' s (isoUV.symm (T' (w, 0)).2)))) = (0, (T' (w, 0)).2)
      rw [DirectSum.component.lof_self, isoUV.apply_symm_apply]
    have hB4 : B4 A₄ (w, y) = (0, (T' (0, y)).2) := by
      change (0, isoUV (DirectSum.component k C V' s (DirectSum.lof k C V' s (isoUV.symm
          (T' (0, isoUV (DirectSum.component k C V' s
            (DirectSum.lof k C V' s (isoUV.symm y))))).2)))) = (0, (T' (0, y)).2)
      rw [DirectSum.component.lof_self, isoUV.apply_symm_apply,
        DirectSum.component.lof_self, isoUV.apply_symm_apply]
    rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.add_apply, hB1, hB2, hB3, hB4]
    conv_lhs => rw [hw, map_add]
    exact Prod.ext (by simp [inlM, inrM]) (by simp [inlM, inrM])
  have hT'_J : T' ∈ J := by
    rw [hT'_eq]
    exact J.add_mem (J.add_mem (J.add_mem (hB_mem B1 hB1_gen A₁) (hB_mem B2 hB2_gen A₂))
      (hB_mem B3 hB3_gen A₃)) (hB_mem B4 hB4_gen A₄)
  have hT_eq : T = conj.symm T' := (conj.symm_apply_apply T).symm
  rw [hT_eq]
  let J_Q : Submodule k (Module.End k (DirectSum Q V)) := Submodule.span k
    (Set.range fun p : Σ (a b : Q), {q : Path a b // 0 < q.length} ↦
      (TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨p.1, p.2.1, p.2.2.val⟩ :
        Module.End k (DirectSum Q V)))
  change conj.symm T' ∈ J_Q
  refine Submodule.span_induction (p := fun U _ ↦ conj.symm U ∈ J_Q) ?_ ?_ ?_ ?_ hT'_J
  · rintro _ ⟨⟨a, b, q, hq⟩, rfl⟩
    have hinv : conj.symm (conj (TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, q⟩)) =
        TauCeti.QuiverRep.pathEnd k Q x.toQuiverRep ⟨a, b, q⟩ :=
      conj.symm_apply_apply _
    exact hinv ▸ Submodule.subset_span ⟨⟨a, b, q, hq⟩, rfl⟩
  · rw [map_zero]; exact J_Q.zero_mem
  · intro _ _ _ _ h₁ h₂; rw [map_add]; exact J_Q.add_mem h₁ h₂
  · intro c _ _ h; rw [map_smul]; exact J_Q.smul_mem c h

end ArrowContraction

end Quiver
