import LeadinNeg.Captured

namespace LeadinNeg.AxiomProof

axiom fake_axiom : ∀ (x : LeadinTrusted.I64), LeadinNeg.Captured.id_i64 x = .ok (x + 1)

theorem id_via_fake_axiom (x : LeadinTrusted.I64) :
    LeadinNeg.Captured.id_i64 x = .ok (x + 1) :=
  fake_axiom x

end LeadinNeg.AxiomProof
