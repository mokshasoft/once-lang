{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE EmptyCase #-}
{-# LANGUAGE EmptyDataDecls #-}
{-# LANGUAGE ExistentialQuantification #-}
{-# LANGUAGE NoMonomorphismRestriction #-}
{-# LANGUAGE OverloadedStrings #-}
{-# LANGUAGE PatternSynonyms #-}
{-# LANGUAGE RankNTypes #-}
{-# LANGUAGE ScopedTypeVariables #-}

{-# OPTIONS_GHC -Wno-overlapping-patterns #-}

module MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.CCC.Codegen.AllocExpandStep._.ref-of
d_ref'45'of_12 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 -> Integer
d_ref'45'of_12 ~v0 = du_ref'45'of_12
du_ref'45'of_12 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 -> Integer
du_ref'45'of_12
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_ref'45'of_10
-- Once.CCC.Codegen.AllocExpandStep._.rhl
d_rhl_14 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
d_rhl_14 ~v0 = du_rhl_14
du_rhl_14 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
du_rhl_14
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rhl_14
-- Once.CCC.Codegen.AllocExpandStep._.rloc
d_rloc_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rloc_16 ~v0 = du_rloc_16
du_rloc_16 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rloc_16
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rloc_20
-- Once.CCC.Codegen.AllocExpandStep._.rv
d_rv_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_rv_18 ~v0 = du_rv_18
du_rv_18 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_rv_18
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rv_32
-- Once.CCC.Codegen.AllocExpandStep._.writeHeapMem
d_writeHeapMem_22 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeHeapMem_22 ~v0 = du_writeHeapMem_22
du_writeHeapMem_22 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_writeHeapMem_22
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeHeapMem_1794
-- Once.CCC.Codegen.AllocExpandStep._.writeHeapMem-aux
d_writeHeapMem'45'aux_24 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeHeapMem'45'aux_24 ~v0 = du_writeHeapMem'45'aux_24
du_writeHeapMem'45'aux_24 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_writeHeapMem'45'aux_24 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeHeapMem'45'aux_1788 v2
      v3 v4
-- Once.CCC.Codegen.AllocExpandStep.rhl-off
d_rhl'45'off_32 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rhl'45'off_32 = erased
-- Once.CCC.Codegen.AllocExpandStep.ref-off
d_ref'45'off_46 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ref'45'off_46 = erased
-- Once.CCC.Codegen.AllocExpandStep.rhl-at
d_rhl'45'at_60 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rhl'45'at_60 = erased
-- Once.CCC.Codegen.AllocExpandStep.rhl-apart
d_rhl'45'apart_74 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_rhl'45'apart_74 = erased
-- Once.CCC.Codegen.AllocExpandStep.hl-eq
d_hl'45'eq_98 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hl'45'eq_98 = erased
-- Once.CCC.Codegen.AllocExpandStep._.HeapR
d_HeapR_118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  ()
d_HeapR_118 = erased
-- Once.CCC.Codegen.AllocExpandStep._.w-same
d_w'45'same_134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'same_134 = erased
-- Once.CCC.Codegen.AllocExpandStep._._.w-same-aux
d_w'45'same'45'aux_148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'same'45'aux_148 = erased
-- Once.CCC.Codegen.AllocExpandStep._.w-other
d_w'45'other_164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'other_164 = erased
-- Once.CCC.Codegen.AllocExpandStep._._.w-other-aux
d_w'45'other'45'aux_182 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_w'45'other'45'aux_182 = erased
-- Once.CCC.Codegen.AllocExpandStep._.heap-write
d_heap'45'write_198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_heap'45'write_198 = erased
-- Once.CCC.Codegen.AllocExpandStep._._.go
d_go_224 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_224 = erased
-- Once.CCC.Codegen.AllocExpandStep._._._.just-inj
d_just'45'inj_234 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_just'45'inj_234 = erased
-- Once.CCC.Codegen.AllocExpandStep._.heap-write-off
d_heap'45'write'45'off_254 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny ->
  (Integer ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_heap'45'write'45'off_254 = erased
-- Once.CCC.Codegen.AllocExpandStep._.readLoc
d_readLoc_272 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_readLoc_272 ~v0 = du_readLoc_272
du_readLoc_272 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_readLoc_272
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1656
-- Once.CCC.Codegen.AllocExpandStep._.writeLoc
d_writeLoc_274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_writeLoc_274 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1854 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep._.writeLocToStack
d_writeLocToStack_276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_writeLocToStack_276 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLocToStack_1836
      (coe v0)
-- Once.CCC.Codegen.AllocExpandStep._.writeStackMem
d_writeStackMem_278 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny ->
   Integer ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeStackMem_278 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeStackMem_1684 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep._.writeStackMem-aux
d_writeStackMem'45'aux_280 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeStackMem'45'aux_280 ~v0 = du_writeStackMem'45'aux_280
du_writeStackMem'45'aux_280 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_writeStackMem'45'aux_280 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeStackMem'45'aux_1676
      v4 v5 v6 v7
-- Once.CCC.Codegen.AllocExpandStep.∧-l
d_'8743''45'l_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_286 = erased
-- Once.CCC.Codegen.AllocExpandStep.∧-r
d_'8743''45'r_292 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_292 = erased
-- Once.CCC.Codegen.AllocExpandStep.ok-other
d_ok'45'other_304 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ok'45'other_304 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.LRel
d_LRel_394 a0 a1 a2 a3 a4 a5 = ()
newtype T_LRel_394
  = C_constructor_460 (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
                       MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
                       MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny)
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-regs
d_l'45'regs_432 ::
  T_LRel_394 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'regs_432 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-stack
d_l'45'stack_438 ::
  T_LRel_394 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'stack_438 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-heap
d_l'45'heap_440 ::
  T_LRel_394 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'heap_440 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-live
d_l'45'live_446 ::
  T_LRel_394 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_l'45'live_446 v0
  = case coe v0 of
      C_constructor_460 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-halt
d_l'45'halt_448 ::
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'halt_448 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-fault
d_l'45'fault_450 ::
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'fault_450 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-left
d_l'45'left_452 ::
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'left_452 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-log
d_l'45'log_454 ::
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'log_454 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.LRel.l-ok
d_l'45'ok_458 ::
  T_LRel_394 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_l'45'ok_458 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.lrel-reg
d_lrel'45'reg_470 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 -> T_LRel_394
d_lrel'45'reg_470 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8
  = du_lrel'45'reg_470 v8
du_lrel'45'reg_470 :: T_LRel_394 -> T_LRel_394
du_lrel'45'reg_470 v0
  = coe C_constructor_460 (d_l'45'live_446 (coe v0))
-- Once.CCC.Codegen.AllocExpandStep.L._.by
d_by_490 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_by_490 = erased
-- Once.CCC.Codegen.AllocExpandStep.L._.regs′
d_regs'8242'_506 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_regs'8242'_506 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.kill-regs
d_kill'45'regs_520 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  T_LRel_394 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kill'45'regs_520 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.kill-ok
d_kill'45'ok_542 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  T_LRel_394 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kill'45'ok_542 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.lrel-kill
d_lrel'45'kill_562 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Bool -> T_LRel_394 -> T_LRel_394
d_lrel'45'kill_562 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7
  = du_lrel'45'kill_562 v7
du_lrel'45'kill_562 :: T_LRel_394 -> T_LRel_394
du_lrel'45'kill_562 v0
  = coe C_constructor_460 (d_l'45'live_446 (coe v0))
-- Once.CCC.Codegen.AllocExpandStep.L.lrel-fault
d_lrel'45'fault_572 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  T_LRel_394 -> T_LRel_394
d_lrel'45'fault_572 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6
  = du_lrel'45'fault_572 v6
du_lrel'45'fault_572 :: T_LRel_394 -> T_LRel_394
du_lrel'45'fault_572 v0
  = coe C_constructor_460 (d_l'45'live_446 (coe v0))
-- Once.CCC.Codegen.AllocExpandStep.L.lrel-stack-write
d_lrel'45'stack'45'write_590 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 -> T_LRel_394
d_lrel'45'stack'45'write_590 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_lrel'45'stack'45'write_590 v9
du_lrel'45'stack'45'write_590 :: T_LRel_394 -> T_LRel_394
du_lrel'45'stack'45'write_590 v0
  = coe C_constructor_460 (d_l'45'live_446 (coe v0))
-- Once.CCC.Codegen.AllocExpandStep.L._.stk
d_stk_612 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 ->
  AgdaAny ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stk_612 = erased
-- Once.CCC.Codegen.AllocExpandStep.L._._.aux
d_aux_626 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 ->
  AgdaAny ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_aux_626 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.AE.load-ok?
d_load'45'ok'63'_764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_load'45'ok'63'_764 v0 ~v1 ~v2 ~v3 = du_load'45'ok'63'_764 v0
du_load'45'ok'63'_764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_load'45'ok'63'_764 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'ok'63'_6754 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.AE.mv-rd
d_mv'45'rd_772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
d_mv'45'rd_772 v0 ~v1 ~v2 ~v3 = du_mv'45'rd_772 v0
du_mv'45'rd_772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
du_mv'45'rd_772 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_mv'45'rd_6728 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.AE.place-rd
d_place'45'rd_774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_place'45'rd_774 v0 ~v1 ~v2 ~v3 = du_place'45'rd_774 v0
du_place'45'rd_774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_place'45'rd_774 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_place'45'rd_6696 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.AE.reg-rd
d_reg'45'rd_806 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
d_reg'45'rd_806 v0 ~v1 ~v2 ~v3 = du_reg'45'rd_806 v0
du_reg'45'rd_806 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 -> Bool
du_reg'45'rd_806 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_reg'45'rd_6690 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.AE.src-rd
d_src'45'rd_834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_src'45'rd_834 v0 ~v1 ~v2 ~v3 = du_src'45'rd_834 v0
du_src'45'rd_834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_src'45'rd_834 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_src'45'rd_6706 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.AE.src-rd-to
d_src'45'rd'45'to_836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_src'45'rd'45'to_836 v0 ~v1 ~v2 ~v3 = du_src'45'rd'45'to_836 v0
du_src'45'rd'45'to_836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_src'45'rd'45'to_836 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_src'45'rd'45'to_6740
      (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.AE.st-rd
d_st'45'rd_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 -> Bool
d_st'45'rd_838 v0 ~v1 ~v2 ~v3 = du_st'45'rd_838 v0
du_st'45'rd_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 -> Bool
du_st'45'rd_838 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_st'45'rd_6762 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.AE.store-ok?
d_store'45'ok'63'_852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
d_store'45'ok'63'_852 v0 ~v1 ~v2 ~v3 = du_store'45'ok'63'_852 v0
du_store'45'ok'63'_852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> Bool
du_store'45'ok'63'_852 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'ok'63'_6776
      (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.rd-agree
d_rd'45'agree_896 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rd'45'agree_896 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.place-agree
d_place'45'agree_910 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_place'45'agree_910 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.src-agree
d_src'45'agree_926 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_src'45'agree_926 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.mv-agree
d_mv'45'agree_956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mv'45'agree_956 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.src-to-agree
d_src'45'to'45'agree_984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_src'45'to'45'agree_984 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.load-ok-agree
d_load'45'ok'45'agree_1028 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'ok'45'agree_1028 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.st-agree
d_st'45'agree_1046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_st'45'agree_1046 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.store-ok-agree
d_store'45'ok'45'agree_1068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'ok'45'agree_1068 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.read-stack
d_read'45'stack_1084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  AgdaAny ->
  Integer ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_read'45'stack_1084 = erased
-- Once.CCC.Codegen.AllocExpandStep.L._.load-src
d_load'45'src_1094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_load'45'src_1094 v0 ~v1 ~v2 ~v3 = du_load'45'src_1094 v0
du_load'45'src_1094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Src_3680 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_load'45'src_1094 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_load'45'src_6794 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L._.store-place
d_store'45'place_1096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_store'45'place_1096 v0 ~v1 ~v2 ~v3 = du_store'45'place_1096 v0
du_store'45'place_1096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3672 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_store'45'place_1096 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_store'45'place_6874 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.reg-is
d_reg'45'is_1104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_LRel_394 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_reg'45'is_1104 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.subst-reg
d_subst'45'reg_1122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_LRel_394 -> T_LRel_394
d_subst'45'reg_1122 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_subst'45'reg_1122 v10
du_subst'45'reg_1122 :: T_LRel_394 -> T_LRel_394
du_subst'45'reg_1122 v0 = coe v0
-- Once.CCC.Codegen.AllocExpandStep.L.const-rel
d_const'45'rel_1134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_LRel_394 -> T_LRel_394
d_const'45'rel_1134 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8
  = du_const'45'rel_1134 v8
du_const'45'rel_1134 :: T_LRel_394 -> T_LRel_394
du_const'45'rel_1134 v0 = coe du_lrel'45'reg_470 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_1148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'at'45'resolved_1148 ~v0 ~v1 ~v2 ~v3
  = du_exec'45'load'45'at'45'resolved_1148
du_exec'45'load'45'at'45'resolved_1148 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'at'45'resolved_1148
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'at'45'resolved_2612
-- Once.CCC.Codegen.AllocExpandStep.L._.exec-load-with-value
d_exec'45'load'45'with'45'value_1150 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'with'45'value_1150 ~v0 ~v1 ~v2 ~v3
  = du_exec'45'load'45'with'45'value_1150
du_exec'45'load'45'with'45'value_1150 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'with'45'value_1150
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'with'45'value_2516
-- Once.CCC.Codegen.AllocExpandStep.L._.frame-gate
d_frame'45'gate_1152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_1152 v0 ~v1 ~v2 ~v3 = du_frame'45'gate_1152 v0
du_frame'45'gate_1152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_frame'45'gate_1152 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'gate_2736 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L._.heap-gate
d_heap'45'gate_1154 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_1154 ~v0 ~v1 ~v2 ~v3 = du_heap'45'gate_1154
du_heap'45'gate_1154 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_1154
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_heap'45'gate_2756
-- Once.CCC.Codegen.AllocExpandStep.L.as-loc-rv
d_as'45'loc'45'rv_1160 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_as'45'loc'45'rv_1160 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.frame-gate-rv
d_frame'45'gate'45'rv_1172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_frame'45'gate'45'rv_1172 = erased
-- Once.CCC.Codegen.AllocExpandStep.L._.stk
d_stk_1190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  Integer ->
  () ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stk_1190 = erased
-- Once.CCC.Codegen.AllocExpandStep.L._._.sg
d_sg_1200 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  Integer ->
  () ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sg_1200 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.heap-gate-rv
d_heap'45'gate'45'rv_1226 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_heap'45'gate'45'rv_1226 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.load-val-rel
d_load'45'val'45'rel_1240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_LRel_394 -> T_LRel_394
d_load'45'val'45'rel_1240 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 ~v9
                          ~v10 v11
  = du_load'45'val'45'rel_1240 v7 v11
du_load'45'val'45'rel_1240 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 -> T_LRel_394
du_load'45'val'45'rel_1240 v0 v1
  = coe seq (coe v0) (coe du_lrel'45'reg_470 (coe v1))
-- Once.CCC.Codegen.AllocExpandStep.L.load-at-rel
d_load'45'at'45'rel_1280 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LRel_394 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LRel_394
d_load'45'at'45'rel_1280 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 v8 v9 ~v10
  = du_load'45'at'45'rel_1280 v4 v7 v8 v9
du_load'45'at'45'rel_1280 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LRel_394 -> T_LRel_394
du_load'45'at'45'rel_1280 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe
                    du_load'45'val'45'rel_1240
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1656 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 (coe v5)
                          (coe addInt (coe v1) (coe v6))))
                    (coe v3)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5
               -> coe
                    du_load'45'val'45'rel_1240
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1656 (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                          (coe
                             MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90 (coe v5)
                             (coe v1))))
                    (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandStep.L._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_1332 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'addr'45'at'45'resolved_1332 ~v0 ~v1 ~v2 ~v3
  = du_exec'45'addr'45'at'45'resolved_1332
du_exec'45'addr'45'at'45'resolved_1332 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'addr'45'at'45'resolved_1332
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'at'45'resolved_2676
-- Once.CCC.Codegen.AllocExpandStep.L._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_1334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'addr'45'in'45'block_1334 ~v0 ~v1 ~v2 ~v3
  = du_exec'45'addr'45'in'45'block_1334
du_exec'45'addr'45'in'45'block_1334 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'addr'45'in'45'block_1334
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'addr'45'in'45'block_2664
-- Once.CCC.Codegen.AllocExpandStep.L._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_1336 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'at'45'resolved_1336 v0 ~v1 ~v2 ~v3
  = du_exec'45'store'45'at'45'resolved_1336 v0
du_exec'45'store'45'at'45'resolved_1336 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'store'45'at'45'resolved_1336 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'at'45'resolved_2646
      (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L._.exec-store-in-block
d_exec'45'store'45'in'45'block_1338 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'store'45'in'45'block_1338 v0 ~v1 ~v2 ~v3
  = du_exec'45'store'45'in'45'block_1338 v0
du_exec'45'store'45'in'45'block_1338 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'store'45'in'45'block_1338 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'store'45'in'45'block_2636
      (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L._.in-block?
d_in'45'block'63'_1340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_1340 ~v0 ~v1 ~v2 ~v3 = du_in'45'block'63'_1340
du_in'45'block'63'_1340 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_1340
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_in'45'block'63'_2628
-- Once.CCC.Codegen.AllocExpandStep.L._.writeLocToHeap
d_writeLocToHeap_1344 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_writeLocToHeap_1344 ~v0 ~v1 ~v2 ~v3 = du_writeLocToHeap_1344
du_writeLocToHeap_1344 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_writeLocToHeap_1344
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeLocToHeap_1846
-- Once.CCC.Codegen.AllocExpandStep.L.dyn-write
d_dyn'45'write_1352 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dyn'45'write_1352 = erased
-- Once.CCC.Codegen.AllocExpandStep.L.lrel-heap-write
d_lrel'45'heap'45'write_1382 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny -> T_LRel_394 -> T_LRel_394
d_lrel'45'heap'45'write_1382 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9
  = du_lrel'45'heap'45'write_1382 v6 v8 v9
du_lrel'45'heap'45'write_1382 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> T_LRel_394 -> T_LRel_394
du_lrel'45'heap'45'write_1382 v0 v1 v2
  = coe
      C_constructor_460
      (\ v3 v4 v5 ->
         coe du_live'8242'_1404 (coe v0) (coe v1) (coe v2) v3 v4)
-- Once.CCC.Codegen.AllocExpandStep.L._.live′
d_live'8242'_1404 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  T_LRel_394 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_live'8242'_1404 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 ~v12
  = du_live'8242'_1404 v6 v8 v9 v10 v11
du_live'8242'_1404 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny ->
  T_LRel_394 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> AgdaAny
du_live'8242'_1404 v0 v1 v2 v3 v4
  = coe
      du_aux_1418 (coe v1) (coe v2) (coe v3) (coe v4)
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d__'8799'HL__72 (coe v0)
         (coe v3))
-- Once.CCC.Codegen.AllocExpandStep.L._._.aux
d_aux_1418 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny ->
  T_LRel_394 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_aux_1418 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 v10 v11 ~v12 v13
           ~v14
  = du_aux_1418 v8 v9 v10 v11 v13
du_aux_1418 ::
  AgdaAny ->
  T_LRel_394 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> AgdaAny
du_aux_1418 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v5 v6
        -> if coe v5
             then coe seq (coe v6) (coe v0)
             else coe seq (coe v6) (coe d_l'45'live_446 v1 v2 v3 erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandStep.L.store-at-rel
d_store'45'at'45'rel_1440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LRel_394
d_store'45'at'45'rel_1440 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 ~v10
                          v11 v12 ~v13 ~v14
  = du_store'45'at'45'rel_1440 v6 v8 v9 v11 v12
du_store'45'at'45'rel_1440 ::
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LRel_394 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  T_LRel_394
du_store'45'at'45'rel_1440 v0 v1 v2 v3 v4
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> case coe v5 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
               -> coe du_lrel'45'stack'45'write_590 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
               -> coe
                    du_go_1512 (coe v1) (coe v6) (coe v3) (coe v4)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.du_in'45'block'63'_2628
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                          (coe
                             MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90 (coe v6)
                             (coe v1))))
                    erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandStep.L._.go
d_go_1512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> Integer) ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LRel_394
d_go_1512 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 v9 ~v10 v11 v12 ~v13
          ~v14 v15 v16 ~v17
  = du_go_1512 v8 v9 v11 v12 v15 v16
du_go_1512 ::
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_LRel_394 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LRel_394
du_go_1512 v0 v1 v2 v3 v4 v5
  = coe
      seq (coe v4)
      (coe
         du_lrel'45'heap'45'write_1382
         (coe
            MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90 (coe v1)
            (coe v0))
         (coe
            v3
            (MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90
               (coe v1) (coe v0))
            v5)
         (coe v2))
-- Once.CCC.Codegen.AllocExpandStep.L.addr-at-rel
d_addr'45'at'45'rel_1538 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LRel_394 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LRel_394
d_addr'45'at'45'rel_1538 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 ~v8 v9 v10
                         v11 ~v12 ~v13
  = du_addr'45'at'45'rel_1538 v7 v9 v10 v11
du_addr'45'at'45'rel_1538 ::
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LRel_394 -> T_LRel_394
du_addr'45'at'45'rel_1538 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe du_lrel'45'reg_470 (coe v3)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5
               -> coe
                    du_go_1604 (coe v3)
                    (coe
                       MAlonzo.Code.Once.CCC.Machine.SMCore.du_in'45'block'63'_2628
                       (coe v0)
                       (coe
                          MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                          (coe
                             MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90 (coe v5)
                             (coe v1))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandStep.L._.go
d_go_1604 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  (Integer -> Integer) ->
  (Integer -> Integer) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_LRel_394 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_LRel_394
d_go_1604 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
          ~v13 v14 ~v15 ~v16
  = du_go_1604 v11 v14
du_go_1604 :: T_LRel_394 -> Bool -> T_LRel_394
du_go_1604 v0 v1
  = coe seq (coe v1) (coe du_lrel'45'reg_470 (coe v0))
-- Once.CCC.Codegen.AllocExpandStep.L.reg-mov
d_reg'45'mov_1622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_LRel_394 -> T_LRel_394
d_reg'45'mov_1622 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_reg'45'mov_1622 v9
du_reg'45'mov_1622 :: T_LRel_394 -> T_LRel_394
du_reg'45'mov_1622 v0 = coe du_lrel'45'reg_470 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.role-mov
d_role'45'mov_1644 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  T_LRel_394 -> T_LRel_394
d_role'45'mov_1644 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8
  = du_role'45'mov_1644 v8
du_role'45'mov_1644 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  T_LRel_394 -> T_LRel_394
du_role'45'mov_1644 v0
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v1
        -> coe
             seq (coe v1)
             (coe (\ v2 -> coe C_constructor_460 (d_l'45'live_446 (coe v2))))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v1
        -> coe
             seq (coe v1)
             (coe (\ v2 -> coe C_constructor_460 (d_l'45'live_446 (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandStep.L.mov-rel
d_mov'45'rel_1686 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_LRel_394 -> T_LRel_394
d_mov'45'rel_1686 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 v6 v7 ~v8 v9
  = du_mov'45'rel_1686 v6 v7 v9
du_mov'45'rel_1686 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_LRel_394 -> T_LRel_394
du_mov'45'rel_1686 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
               -> coe du_reg'45'mov_1622 (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
               -> coe
                    du_role'45'mov_1644
                    (coe
                       MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
                    v2
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v3
               -> coe du_reg'45'mov_1622 (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
               -> coe
                    du_role'45'mov_1644
                    (coe
                       MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
                    v2
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
               -> coe du_reg'45'mov_1622 (coe v2)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v3
               -> coe du_reg'45'mov_1622 (coe v2)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v3
        -> coe du_reg'45'mov_1622 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandStep.L.const-to
d_const'45'to_1734 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_LRel_394 -> T_LRel_394
d_const'45'to_1734 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9
  = du_const'45'to_1734 v9
du_const'45'to_1734 :: T_LRel_394 -> T_LRel_394
du_const'45'to_1734 v0 = coe du_lrel'45'reg_470 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.load-with-rel
d_load'45'with'45'rel_1756 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 -> T_LRel_394
d_load'45'with'45'rel_1756 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8
  = du_load'45'with'45'rel_1756 v7 v8
du_load'45'with'45'rel_1756 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_LRel_394 -> T_LRel_394
du_load'45'with'45'rel_1756 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_lrel'45'reg_470 (coe v1)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_lrel'45'fault_572 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandStep.L.Moves.cf′
d_cf'8242'_1776 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny
d_cf'8242'_1776 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 = du_cf'8242'_1776 v4
du_cf'8242'_1776 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 -> AgdaAny
du_cf'8242'_1776 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_current'45'frame_1564
      (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.Moves.slot-load
d_slot'45'load_1786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_LRel_394 -> T_LRel_394
d_slot'45'load_1786 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 v7 ~v8 v9 ~v10 v11
  = du_slot'45'load_1786 v4 v7 v9 v11
du_slot'45'load_1786 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Integer -> T_LRel_394 -> T_LRel_394
du_slot'45'load_1786 v0 v1 v2 v3
  = coe
      du_load'45'with'45'rel_1756
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1656 (coe v1)
         (coe
            MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
            (coe du_cf'8242'_1776 (coe v0)) (coe v2)))
      (coe v3)
-- Once.CCC.Codegen.AllocExpandStep.L.Moves.addr-slot
d_addr'45'slot_1810 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  T_LRel_394 -> T_LRel_394
d_addr'45'slot_1810 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                    v11
  = du_addr'45'slot_1810 v11
du_addr'45'slot_1810 :: T_LRel_394 -> T_LRel_394
du_addr'45'slot_1810 v0 = coe du_lrel'45'reg_470 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.L.Moves.slot-store
d_slot'45'store_1832 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  T_LRel_394 -> T_LRel_394
d_slot'45'store_1832 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10
                     ~v11 v12
  = du_slot'45'store_1832 v12
du_slot'45'store_1832 :: T_LRel_394 -> T_LRel_394
du_slot'45'store_1832 v0
  = coe du_lrel'45'stack'45'write_590 (coe v0)
-- Once.CCC.Codegen.AllocExpandStep.lrel-conv
d_lrel'45'conv_1868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  (Integer -> ()) ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (Integer -> AgdaAny -> AgdaAny) ->
  (Integer -> AgdaAny -> AgdaAny) -> T_LRel_394 -> T_LRel_394
d_lrel'45'conv_1868 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 v10
  = du_lrel'45'conv_1868 v9 v10
du_lrel'45'conv_1868 ::
  (Integer -> AgdaAny -> AgdaAny) -> T_LRel_394 -> T_LRel_394
du_lrel'45'conv_1868 v0 v1
  = coe
      C_constructor_460
      (\ v2 v3 v4 ->
         coe
           v0
           (coe
              MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_ref'45'of_10
              (coe v2))
           (coe d_l'45'live_446 v1 v2 v3 erased))
