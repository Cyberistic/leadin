import LeadinTrusted.Semantics
import CryptoVerified.MLDSACaptured

namespace CryptoVerified.MLDSASpec

def MLDSA_Q : Int := 8380417

def MLDSA_R : Int := 2 ^ 32

def modEqQ (x y : Int) : Prop := (x - y) % MLDSA_Q = 0

end CryptoVerified.MLDSASpec
