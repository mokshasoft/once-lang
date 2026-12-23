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

module MAlonzo.Code.Once.LinCore.VCode.Emit.Stop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.LinCore.Core.FlatTypes
import qualified MAlonzo.Code.Once.LinCore.VCode.Syntax
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.LinCore.VCode.Emit.Stop._.Step.Mem
d_Mem_22 a0 a1 a2 a3 a4 a5 = ()
-- Once.LinCore.VCode.Emit.Stop._.Step.run
d_run_74 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_run_74 ~v0 ~v1 = du_run_74
du_run_74 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20) ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
du_run_74 v0 v1 v2 v3 v4 v5
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_run_358 v0 v4 v5
-- Once.LinCore.VCode.Emit.Stop._.Step.Mem.alloc
d_alloc_108 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_alloc_108 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.Step.Mem.loc
d_loc_110 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_loc_110 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.Pub
d_Pub_114 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> ()
d_Pub_114 = erased
-- Once.LinCore.VCode.Emit.Stop._.FlatState
d_FlatState_118 a0 a1 = ()
-- Once.LinCore.VCode.Emit.Stop._.FlatState.falloc
d_falloc_126 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_falloc_126 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.FlatState.fclosure
d_fclosure_128 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_128 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.FlatState.flink
d_flink_130 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_130 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.FlatState.floc
d_floc_132 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_floc_132 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.FlatState.fpc
d_fpc_134 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_134 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.FlatState.fret
d_fret_136 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_136 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.exec-abstract
d_exec'45'abstract_140 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_140 ~v0 v1 = du_exec'45'abstract_140 v1
du_exec'45'abstract_140 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'abstract_140 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_exec'45'abstract_6938
      (coe v0)
-- Once.LinCore.VCode.Emit.Stop._.readLoc
d_readLoc_144 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_readLoc_144 ~v0 ~v1 = du_readLoc_144
du_readLoc_144 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_readLoc_144
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1656
-- Once.LinCore.VCode.Emit.Stop._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_148 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'at'45'resolved_148 ~v0 ~v1
  = du_exec'45'load'45'at'45'resolved_148
du_exec'45'load'45'at'45'resolved_148 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'at'45'resolved_148
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'at'45'resolved_2612
-- Once.LinCore.VCode.Emit.Stop._.exec-load-with-value
d_exec'45'load'45'with'45'value_150 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_exec'45'load'45'with'45'value_150 ~v0 ~v1
  = du_exec'45'load'45'with'45'value_150
du_exec'45'load'45'with'45'value_150 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
du_exec'45'load'45'with'45'value_150
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_exec'45'load'45'with'45'value_2516
-- Once.LinCore.VCode.Emit.Stop._.frame-gate
d_frame'45'gate_152 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_152 ~v0 v1 = du_frame'45'gate_152 v1
du_frame'45'gate_152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_frame'45'gate_152 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_frame'45'gate_2736 (coe v0)
-- Once.LinCore.VCode.Emit.Stop.NS
d_NS_154 a0 a1 a2 = ()
data T_NS_154
  = C_ns'45'lit_162 | C_ns'45'tag_166 | C_ns'45'code_170 |
    C_ns'45'heap_174
-- Once.LinCore.VCode.Emit.Stop.heapOf
d_heapOf_176 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heapOf_176 ~v0 ~v1 v2 = du_heapOf_176 v2
du_heapOf_176 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heapOf_176 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v3
                  -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
                _ -> coe v1
         _ -> coe v1)
-- Once.LinCore.VCode.Emit.Stop.gate-ns
d_gate'45'ns_186 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_NS_154 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gate'45'ns_186 = erased
-- Once.LinCore.VCode.Emit.Stop.ldOut
d_ldOut_204 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_ldOut_204 ~v0 ~v1 v2 v3 v4 = du_ldOut_204 v2 v3 v4
du_ldOut_204 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_ldOut_204 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_readLoc_1656 (coe v2)
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.du_offsetLoc_90 (coe v3)
                (coe v0))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Stop.ld-res
d_ld'45'res_224 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ld'45'res_224 = erased
-- Once.LinCore.VCode.Emit.Stop.heap-same
d_heap'45'same_250 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_NS_154 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_heap'45'same_250 = erased
-- Once.LinCore.VCode.Emit.Stop.HeapNS
d_HeapNS_286 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 -> ()
d_HeapNS_286 = erased
-- Once.LinCore.VCode.Emit.Stop.ld-ns
d_ld'45'ns_302 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_NS_154 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
d_ld'45'ns_302 ~v0 ~v1 v2 v3 v4 ~v5 v6 v7 v8
  = du_ld'45'ns_302 v2 v3 v4 v6 v7 v8
du_ld'45'ns_302 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  T_NS_154 ->
  Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
du_ld'45'ns_302 v0 v1 v2 v3 v4 v5
  = coe
      seq (coe v1)
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v6
           -> case coe v6 of
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v7
                  -> coe
                       v3
                       (MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90
                          (coe v7) (coe v2))
                       v4 v5
                _ -> MAlonzo.RTE.mazUnreachableError
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.LinCore.VCode.Emit.Stop.lw-hns
d_lw'45'hns_346 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
d_lw'45'hns_346 ~v0 ~v1 ~v2 v3 ~v4 v5 = du_lw'45'hns_346 v3 v5
du_lw'45'hns_346 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
du_lw'45'hns_346 v0 v1 = coe seq (coe v0) (coe v1)
-- Once.LinCore.VCode.Emit.Stop.lw-ns
d_lw'45'ns_368 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
d_lw'45'ns_368 ~v0 ~v1 v2 ~v3 v4 ~v5 = du_lw'45'ns_368 v2 v4
du_lw'45'ns_368 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  T_NS_154
du_lw'45'ns_368 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2 -> coe v1 v2 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.LinCore.VCode.Emit.Stop.Words._.Mem
d_Mem_390 a0 a1 a2 = ()
-- Once.LinCore.VCode.Emit.Stop.Words._.run
d_run_400 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
d_run_400 ~v0 v1 ~v2 = du_run_400 v1
du_run_400 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340
du_run_400 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.du_run_358 (coe v0)
-- Once.LinCore.VCode.Emit.Stop.Words._.Mem.alloc
d_alloc_404 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_alloc_404 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Emit.Stop.Words._.Mem.loc
d_loc_406 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_loc_406 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Emit.Stop.Words.run-by
d_run'45'by_416 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_run'45'by_416 ~v0 v1 ~v2 v3 ~v4 v5 v6 v7 v8
  = du_run'45'by_416 v1 v3 v5 v6 v7 v8
du_run'45'by_416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  AgdaAny -> AgdaAny -> AgdaAny
du_run'45'by_416 v0 v1 v2 v3 v4 v5
  = coe
      du_go_436 (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_gate'45'ok_1246 (coe v0)
         (coe v1) (coe v2) (coe v3))
-- Once.LinCore.VCode.Emit.Stop.Words._.go
d_go_436 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  (MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 -> ()) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  AgdaAny -> AgdaAny -> Bool -> AgdaAny
d_go_436 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 v7 v8 v9 = du_go_436 v7 v8 v9
du_go_436 :: AgdaAny -> AgdaAny -> Bool -> AgdaAny
du_go_436 v0 v1 v2 = if coe v2 then coe v0 else coe v1
-- Once.LinCore.VCode.Emit.Stop.Words.OutNS
d_OutNS_438 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 -> ()
d_OutNS_438 = erased
-- Once.LinCore.VCode.Emit.Stop.Words.run-ns
d_run'45'ns_448 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
d_run'45'ns_448 ~v0 v1 ~v2 v3 v4 v5 v6
  = du_run'45'ns_448 v1 v3 v4 v5 v6
du_run'45'ns_448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
du_run'45'ns_448 v0 v1 v2 v3 v4
  = coe
      du_run'45'by_416 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      erased
-- Once.LinCore.VCode.Emit.Stop.Words.run-hns
d_run'45'hns_464 ::
  MAlonzo.Code.Once.Spec.Numerics.T_TargetNum_6 ->
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.LinCore.Core.FlatTypes.T_Base_48 ->
   AgdaAny ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  ((MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
    MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
d_run'45'hns_464 ~v0 v1 ~v2 v3 v4 v5 v6 v7
  = du_run'45'hns_464 v1 v3 v4 v5 v6 v7
du_run'45'hns_464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3700 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  ((MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
    MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
   MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_NS_154
du_run'45'hns_464 v0 v1 v2 v3 v4 v5
  = coe
      du_run'45'by_416 (coe v0) (coe v1) (coe v2) (coe v3) (coe v5 v4)
      (coe v4)
-- Once.LinCore.VCode.Emit.Stop.Stopped._.Mem
d_Mem_486 a0 a1 a2 = ()
-- Once.LinCore.VCode.Emit.Stop.Stopped._.Mem.alloc
d_alloc_492 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1432
d_alloc_492 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_alloc_348 (coe v0)
-- Once.LinCore.VCode.Emit.Stop.Stopped._.Mem.loc
d_loc_494 ::
  MAlonzo.Code.Once.LinCore.VCode.Syntax.T_Mem_340 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1046
d_loc_494 v0
  = coe MAlonzo.Code.Once.LinCore.VCode.Syntax.d_loc_346 (coe v0)
-- Once.LinCore.VCode.Emit.Stop.Stopped.Stop
d_Stop_500 a0 a1 a2 a3 a4 = ()
data T_Stop_500 = C_constructor_522
-- Once.LinCore.VCode.Emit.Stop.Stopped.Stop.v-halted
d_v'45'halted_514 ::
  T_Stop_500 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_v'45'halted_514 = erased
-- Once.LinCore.VCode.Emit.Stop.Stopped.Stop.f-halted
d_f'45'halted_516 ::
  T_Stop_500 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f'45'halted_516 = erased
-- Once.LinCore.VCode.Emit.Stop.Stopped.Stop.end-eq
d_end'45'eq_518 ::
  T_Stop_500 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_end'45'eq_518 = erased
-- Once.LinCore.VCode.Emit.Stop.Stopped.Stop.log-eq
d_log'45'eq_520 ::
  T_Stop_500 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_log'45'eq_520 = erased
