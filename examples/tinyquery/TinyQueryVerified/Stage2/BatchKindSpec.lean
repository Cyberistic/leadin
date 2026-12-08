import LeadinTrusted.Semantics
import TinyQueryVerified.Stage2.BatchKindCaptured

namespace TinyQueryVerified.Stage2.BatchKindSpec

open LeadinTrusted
open TinyQueryVerified.Stage2.BatchKindCaptured

def allNullCells (cells : OdinSlice Cell) : Bool :=
  cells.all (fun c => c.kind == .NULL)

end TinyQueryVerified.Stage2.BatchKindSpec
