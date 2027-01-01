import Vaults.Providers

namespace Vaults.Composition
open Runtime Workspaces Providers

-- A successful provider instruction has an actual pending grant in the
-- original workspace. This connects dispatch to the single-ticket model.
def Authorized (w : Workspace) (s : Session) (q : ScopedOp) (r : Boundary.Result) : Prop :=
  Release.current w.release ∧
  ∃ g, w.locker.pending.lookup q.op.id = some g ∧
    Approvals.allowed (view w.locker w.release.now.toNat) g.ticket ⟨s.subject, q.op.action⟩ ∧
    r = (Boundary.run w.release (view w.locker w.release.now.toNat) g
      ⟨s.subject, q.op.action⟩).2

theorem dispatchWitness (w : Workspace) (s : Session) (q : ScopedOp)
    (ok : (dispatch w.release w.locker s.subject q.op).2 ≠ .deny) :
    Authorized w s q (dispatch w.release w.locker s.subject q.op).2 := by
  cases found : w.locker.pending.lookup q.op.id with
  | none => simp [dispatch, found] at ok
  | some g =>
    simp only [dispatch, found] at ok ⊢
    obtain ⟨cur, valid, _⟩ := Boundary.successful _ _ _ _ ok
    exact ⟨cur, g, found, valid, rfl⟩

variable (p : Portfolio) (cfg : Domain → Requirements) (c : Crypto) (i : Identity)
  (d : Option Decision) (q : ScopedOp)

theorem endToEnd (h : (invoke p cfg c (some i) d q).2 ≠ .deny) :
    i.provider = (cfg q.domain).authn ∧ compatible (cfg q.domain) c q.op = true ∧
    restrict (cfg q.domain) i.session q d = true ∧
    accepts (p q.domain) i.session q = true ∧
    Authorized (p q.domain) i.session q (invoke p cfg c (some i) d q).2 ∧
    ((invoke p cfg c (some i) d q).1 q.domain).locker.pending.lookup q.op.id = none := by
  simp only [invoke, execute] at h ⊢
  split at h
  · rename_i gate
    simp only [if_pos gate]
    simp only [Bool.and_eq_true, beq_iff_eq] at gate
    split at h
    · rename_i member
      simp only [if_pos member, put, if_true]
      exact ⟨gate.1.1, gate.1.2, gate.2, member, dispatchWitness _ _ _ h,
        dispatchOnce _ _ _ _ h⟩
    · contradiction
  · contradiction

theorem isolated (other : Domain) (different : other ≠ q.domain) :
    (invoke p cfg c (some i) d q).1 other = p other := by
  simp only [invoke]
  split
  · exact localEffect _ _ _ _ different
  · rfl

theorem nonExportRequired (req : (cfg q.domain).nonexportable = true)
    (soft : c.nonexportable = false) :
    invoke p cfg c (some i) d q = (p, .deny) := by
  simp [invoke, compatible, req, soft]

theorem offboardWins (company : Id) (op : ClientOp)
    (issuer : i.session.issuer = .company company) :
    let p' := offboard p company i.session.subject
    invoke p' cfg c (some i) d ⟨.company company, op⟩ = (p', .deny) := by
  apply cannotExpand
  simpa [← issuer] using (show execute (offboard p company i.session.subject)
    ⟨.company company, i.session.subject, i.session.freshAuthority⟩ ⟨.company company, op⟩ =
    (offboard p company i.session.subject, .deny) from exitDenies _ _ _ _ _)

end Vaults.Composition
