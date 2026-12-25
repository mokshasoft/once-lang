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

module MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen
import qualified MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core

-- Once.CCC.Codegen.AllocExpandRun._.FlatState
d_FlatState_12 a0 = ()
-- Once.CCC.Codegen.AllocExpandRun._.fetch
d_fetch_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
d_fetch_16 ~v0 = du_fetch_16
du_fetch_16 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758
du_fetch_16 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.AllocExpandRun._.flat-exec-instr
d_flat'45'exec'45'instr_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'exec'45'instr_18 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'exec'45'instr_2500
      (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.FlatState.falloc
d_falloc_22 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1484
d_falloc_22 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.FlatState.fclosure
d_fclosure_24 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_24 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.FlatState.flink
d_flink_26 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_26 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.FlatState.floc
d_floc_28 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_floc_28 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.FlatState.fpc
d_fpc_30 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_30 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.FlatState.fret
d_fret_32 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_32 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.FlatSteps
d_FlatSteps_38 a0 a1 a2 a3 a4 = ()
-- Once.CCC.Codegen.AllocExpandRun._.blk
d_blk_52 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_blk_52 ~v0 = du_blk_52
du_blk_52 ::
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_blk_52
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52
-- Once.CCC.Codegen.AllocExpandRun._.rec-loc
d_rec'45'loc_54 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
d_rec'45'loc_54 ~v0 = du_rec'45'loc_54
du_rec'45'loc_54 ::
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
du_rec'45'loc_54
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rec'45'loc_56
-- Once.CCC.Codegen.AllocExpandRun._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_60 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_forgetHeapMem'45'aux_60 ~v0 = du_forgetHeapMem'45'aux_60
du_forgetHeapMem'45'aux_60 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_forgetHeapMem'45'aux_60 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_forgetHeapMem'45'aux_1866
      v2 v3
-- Once.CCC.Codegen.AllocExpandRun._.writeHeapMem
d_writeHeapMem_64 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeHeapMem_64 ~v0 = du_writeHeapMem_64
du_writeHeapMem_64 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_writeHeapMem_64
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeHeapMem_1852
-- Once.CCC.Codegen.AllocExpandRun._.writeHeapMem-aux
d_writeHeapMem'45'aux_66 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeHeapMem'45'aux_66 ~v0 = du_writeHeapMem'45'aux_66
du_writeHeapMem'45'aux_66 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_writeHeapMem'45'aux_66 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeHeapMem'45'aux_1846 v2
      v3 v4
-- Once.CCC.Codegen.AllocExpandRun._.writeLoc
d_writeLoc_68 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_writeLoc_68 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1912 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.writeLocToHeap
d_writeLocToHeap_70 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_writeLocToHeap_70 ~v0 = du_writeLocToHeap_70
du_writeLocToHeap_70 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_writeLocToHeap_70
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeLocToHeap_1904
-- Once.CCC.Codegen.AllocExpandRun.dyn-write
d_dyn'45'write_78 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dyn'45'write_78 = erased
-- Once.CCC.Codegen.AllocExpandRun.put-cell
d_put'45'cell_100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_put'45'cell_100 ~v0 v1 v2 v3 v4 = du_put'45'cell_100 v1 v2 v3 v4
du_put'45'cell_100 ::
  Bool ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_put'45'cell_100 v0 v1 v2 v3
  = if coe v0
      then coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeHeapMem_1852 (coe v1)
             (coe v2) (coe v3)
      else coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_forgetHeapMem_1870 (coe v1)
             (coe v2)
-- Once.CCC.Codegen.AllocExpandRun.dead-upd
d_dead'45'upd_114 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> Integer -> (Integer -> Bool) -> Integer -> Bool
d_dead'45'upd_114 ~v0 v1 v2 v3 = du_dead'45'upd_114 v1 v2 v3
du_dead'45'upd_114 ::
  Bool -> Integer -> (Integer -> Bool) -> Integer -> Bool
du_dead'45'upd_114 v0 v1 v2
  = if coe v0
      then coe v2
      else coe
             MAlonzo.Code.Once.CCC.Machine.SMCore.du_gp'45'upd_160 (coe v1)
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10) (coe v2)
-- Once.CCC.Codegen.AllocExpandRun.rec-put
d_rec'45'put_124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
d_rec'45'put_124 ~v0 v1 v2 v3 v4 = du_rec'45'put_124 v1 v2 v3 v4
du_rec'45'put_124 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098
du_rec'45'put_124 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1134
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1120 (coe v0))
      (coe
         du_put'45'cell_100 (coe v2)
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1122 (coe v0))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rec'45'loc_56
            (coe v1))
         (coe v3))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1124 (coe v0))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1126 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1128 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1130 (coe v0))
      (coe
         du_dead'45'upd_114 (coe v2) (coe v1)
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1132 (coe v0)))
-- Once.CCC.Codegen.AllocExpandRun.cell-of
d_cell'45'of_134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_cell'45'of_134 ~v0 v1 v2 = du_cell'45'of_134 v1 v2
du_cell'45'of_134 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_cell'45'of_134 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.CCC.Codegen.AllocExpandRun.restore
d_restore_140 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128
d_restore_140 ~v0 v1 v2 v3 = du_restore_140 v1 v2 v3
du_restore_140 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Registers_128
du_restore_140 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkRegs_156
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_input1_144 (coe v0))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v1) (coe v2)
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_output_146 (coe v0)))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_gp_148 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_gp'45'ok_150 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_in1'45'ok_152 (coe v0))
      (coe v1)
-- Once.CCC.Codegen.AllocExpandRun.pc-same
d_pc'45'same_156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pc'45'same_156 = erased
-- Once.CCC.Codegen.AllocExpandRun._.go
d_go_170 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_170 = erased
-- Once.CCC.Codegen.AllocExpandRun._.go
d_go_186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_186 = erased
-- Once.CCC.Codegen.AllocExpandRun.pc-other
d_pc'45'other_200 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pc'45'other_200 = erased
-- Once.CCC.Codegen.AllocExpandRun._.go
d_go_218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_218 = erased
-- Once.CCC.Codegen.AllocExpandRun._.go
d_go_238 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_238 = erased
-- Once.CCC.Codegen.AllocExpandRun.du-same
d_du'45'same_246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  (Integer -> Bool) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_du'45'same_246 = erased
-- Once.CCC.Codegen.AllocExpandRun.du-other
d_du'45'other_260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Integer ->
  Integer ->
  (Integer -> Bool) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_du'45'other_260 = erased
-- Once.CCC.Codegen.AllocExpandRun.rs-put
d_rs'45'put_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rs'45'put_286 = erased
-- Once.CCC.Codegen.AllocExpandRun._.one
d_one_312 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_one_312 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 ~v7 = du_one_312 v4 v5 v6
du_one_312 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_one_312 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.C__'8759'__502 v0
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) (coe v2))
      (coe MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.C_'91''93'_492)
-- Once.CCC.Codegen.AllocExpandRun._.run-store-rec
d_run'45'store'45'rec_334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'store'45'rec_334 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7
  = du_run'45'store'45'rec_334 v3
du_run'45'store'45'rec_334 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'store'45'rec_334 v0
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736 (coe v0)))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-store-rec-live
d_run'45'store'45'rec'45'live_358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'store'45'rec'45'live_358 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7
                                  ~v8
  = du_run'45'store'45'rec'45'live_358 v3
du_run'45'store'45'rec'45'live_358 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'store'45'rec'45'live_358 v0
  = coe du_run'45'store'45'rec_334 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.run-load-rec
d_run'45'load'45'rec_384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'load'45'rec_384 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_run'45'load'45'rec_384 v3
du_run'45'load'45'rec_384 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'load'45'rec_384 v0
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736 (coe v0)))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-load-saved
d_run'45'load'45'saved_416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'load'45'saved_416 ~v0 ~v1 ~v2 v3 ~v4 v5 ~v6 ~v7 ~v8 ~v9
                           ~v10 ~v11
  = du_run'45'load'45'saved_416 v3 v5
du_run'45'load'45'saved_416 ::
  Integer ->
  Bool ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'load'45'saved_416 v0 v1
  = if coe v1
      then coe du_run'45'load'45'rec_384 (coe v0)
      else coe
             du_one_312
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
                (coe
                   MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
                   (coe
                      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736 (coe v0)))
                (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
             erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-mov-out
d_run'45'mov'45'out_460 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'mov'45'out_460 ~v0 ~v1 ~v2 ~v3 ~v4
  = du_run'45'mov'45'out_460
du_run'45'mov'45'out_460 ::
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'mov'45'out_460
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-mov-in
d_run'45'mov'45'in_470 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'mov'45'in_470 ~v0 ~v1 ~v2 ~v3 ~v4
  = du_run'45'mov'45'in_470
du_run'45'mov'45'in_470 ::
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'mov'45'in_470
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._._.find-label
d_find'45'label_480 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
d_find'45'label_480 v0 ~v1 = du_find'45'label_480 v0
du_find'45'label_480 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 -> Maybe Integer
du_find'45'label_480 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_find'45'label_222 (coe v0)
-- Once.CCC.Codegen.AllocExpandRun._.run-store-at0
d_run'45'store'45'at0_486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'store'45'at0_486 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_run'45'store'45'at0_486
du_run'45'store'45'at0_486 ::
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'store'45'at0_486
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
            (coe (0 :: Integer))))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-store-rec-r
d_run'45'store'45'rec'45'r_520 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'store'45'rec'45'r_520 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 ~v7 ~v8
                               ~v9
  = du_run'45'store'45'rec'45'r_520 v3 v4
du_run'45'store'45'rec'45'r_520 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'store'45'rec'45'r_520 v0 v1
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3762 (coe v0)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736 (coe v1)))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._._.∧-l
d_'8743''45'l_546 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'l_546 = erased
-- Once.CCC.Codegen.AllocExpandRun._._.∧-r
d_'8743''45'r_554 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_554 = erased
-- Once.CCC.Codegen.AllocExpandRun._.run-link
d_run'45'link_582 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'link_582 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                  ~v12 ~v13 ~v14
  = du_run'45'link_582 v3 v4
du_run'45'link_582 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'link_582 v0 v1
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3786
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 (coe v0)
            (coe v1)))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._._.∧-r
d_'8743''45'r_618 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8743''45'r_618 = erased
-- Once.CCC.Codegen.AllocExpandRun._.run-branch-taken
d_run'45'branch'45'taken_648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Cond_886 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'branch'45'taken_648 ~v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7 ~v8 ~v9
                             ~v10
  = du_run'45'branch'45'taken_648 v3 v4 v5
du_run'45'branch'45'taken_648 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Cond_886 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'branch'45'taken_648 v0 v1 v2
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674
            (coe v0) (coe v1) (coe v2)))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-branch-not
d_run'45'branch'45'not_680 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Cond_886 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'branch'45'not_680 ~v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7 ~v8
  = du_run'45'branch'45'not_680 v3 v4 v5
du_run'45'branch'45'not_680 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Cond_886 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'branch'45'not_680 v0 v1 v2
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3674
            (coe v0) (coe v1) (coe v2)))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-jmp
d_run'45'jmp_704 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'jmp_704 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7
  = du_run'45'jmp_704 v3
du_run'45'jmp_704 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'jmp_704 v0
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3670 (coe v0)))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-label
d_run'45'label_724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'label_724 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_run'45'label_724 v3
du_run'45'label_724 ::
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'label_724 v0
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3778
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3668 (coe v0)))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-alloc
d_run'45'alloc_740 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'alloc_740 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 ~v7
  = du_run'45'alloc_740 v3 v4
du_run'45'alloc_740 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'alloc_740 v0 v1
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3774
         (coe v0) (coe v1))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-load-rec-in
d_run'45'load'45'rec'45'in_764 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'load'45'rec'45'in_764 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8
                               ~v9
  = du_run'45'load'45'rec'45'in_764 v3
du_run'45'load'45'rec'45'in_764 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'load'45'rec'45'in_764 v0
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3736 (coe v0)))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.mov-ok
d_mov'45'ok_790 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1098 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'ok_790 = erased
-- Once.CCC.Codegen.AllocExpandRun._.run-mov-to
d_run'45'mov'45'to_818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'mov'45'to_818 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7
  = du_run'45'mov'45'to_818 v3
du_run'45'mov'45'to_818 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'mov'45'to_818 v0
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3740
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
         (coe v0))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-dead
d_run'45'dead_838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'dead_838 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_run'45'dead_838 v3
du_run'45'dead_838 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'dead_838 v0
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3776
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'dead_902 (coe v0)))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-load-at0
d_run'45'load'45'at0_854 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'load'45'at0_854 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_run'45'load'45'at0_854
du_run'45'load'45'at0_854 ::
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'load'45'at0_854
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3742
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3734
               (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
               (coe (0 :: Integer))))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun._.run-tag
d_run'45'tag_884 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'tag_884 ~v0 ~v1 ~v2 v3 ~v4 ~v5 = du_run'45'tag_884 v3
du_run'45'tag_884 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'tag_884 v0
  = coe
      du_one_312
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3760
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3748 (coe v0))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
      erased erased
-- Once.CCC.Codegen.AllocExpandRun.hw-same′
d_hw'45'same'8242'_900 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hw'45'same'8242'_900 = erased
-- Once.CCC.Codegen.AllocExpandRun._.go
d_go_914 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_914 = erased
-- Once.CCC.Codegen.AllocExpandRun.hw-other′
d_hw'45'other'8242'_930 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hw'45'other'8242'_930 = erased
-- Once.CCC.Codegen.AllocExpandRun._.go
d_go_948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_948 = erased
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut
d_HeadsOut_962 a0 a1 a2 a3 = ()
data T_HeadsOut_962
  = C_constructor_1018 MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
                       MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-pc
d_h'45'pc_994 ::
  T_HeadsOut_962 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'45'pc_994 = erased
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-regs
d_h'45'regs_996 ::
  T_HeadsOut_962 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'45'regs_996 = erased
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-stack
d_h'45'stack_998 ::
  T_HeadsOut_962 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'45'stack_998 = erased
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-flags
d_h'45'flags_1000 ::
  T_HeadsOut_962 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_h'45'flags_1000 v0
  = case coe v0 of
      C_constructor_1018 v4 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-alloc
d_h'45'alloc_1002 ::
  T_HeadsOut_962 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'45'alloc_1002 = erased
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-dead
d_h'45'dead_1004 ::
  T_HeadsOut_962 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'45'dead_1004 = erased
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-rest
d_h'45'rest_1006 ::
  T_HeadsOut_962 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_h'45'rest_1006 v0
  = case coe v0 of
      C_constructor_1018 v4 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-head
d_h'45'head_1010 ::
  T_HeadsOut_962 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'45'head_1010 = erased
-- Once.CCC.Codegen.AllocExpandRun.HeadsOut.h-other
d_h'45'other_1016 ::
  T_HeadsOut_962 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (Integer ->
   MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_h'45'other_1016 = erased
-- Once.CCC.Codegen.AllocExpandRun.heads-run
d_heads'45'run_1036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_heads'45'run_1036 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_heads'45'run_1036 v3 v4
du_heads'45'run_1036 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_heads'45'run_1036 v0 v1
  = case coe v1 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                (coe MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.C_'91''93'_492)
                (coe
                   C_constructor_1018
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                      (coe
                         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))))
      _ -> let v2 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                du_go_1092 (coe v2)
                (coe
                   du_heads'45'run_1036 (coe du_x'8321'_1084 (coe v0) (coe v2))
                   (coe v2)))
-- Once.CCC.Codegen.AllocExpandRun._.v
d_v_1082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_v_1082 ~v0 ~v1 ~v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 = du_v_1082 v3
du_v_1082 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_v_1082 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1118
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
-- Once.CCC.Codegen.AllocExpandRun._.x₁
d_x'8321'_1084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8321'_1084 ~v0 ~v1 ~v2 v3 v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_x'8321'_1084 v3 v4
du_x'8321'_1084 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8321'_1084 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeLocToHeap_1904
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rec'45'loc_56
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_head'45'word_28
               (coe v1)))
         (coe du_v_1082 (coe v0)))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0))
-- Once.CCC.Codegen.AllocExpandRun._.st₁
d_st'8321'_1086 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_st'8321'_1086 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 ~v7 ~v8 ~v9
  = du_st'8321'_1086 v4
du_st'8321'_1086 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_st'8321'_1086 v0
  = coe
      du_run'45'store'45'rec'45'live_358
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_head'45'word_28
         (coe v0))
-- Once.CCC.Codegen.AllocExpandRun._.go
d_go_1092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1092 ~v0 ~v1 ~v2 ~v3 v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
  = du_go_1092 v4 v10
du_go_1092 ::
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1092 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v2 v3
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.du_FlatSteps'45''43''43'_1394
                          (coe du_st'8321'_1086 (coe v0)) (coe v4))
                       (coe
                          C_constructor_1018 (d_h'45'flags_1000 (coe v5))
                          (d_h'45'rest_1006 (coe v5))))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandRun._._.hd
d_hd_1106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486 ->
  T_HeadsOut_962 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hd_1106 = erased
-- Once.CCC.Codegen.AllocExpandRun._._._.by
d_by_1116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486 ->
  T_HeadsOut_962 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_by_1116 = erased
-- Once.CCC.Codegen.AllocExpandRun._._._._.suc-inj
d_suc'45'inj_1128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (Integer ->
   MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486 ->
  T_HeadsOut_962 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_suc'45'inj_1128 = erased
-- Once.CCC.Codegen.AllocExpandRun._.run-allocB
d_run'45'allocB_1166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3758] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run'45'allocB_1166 ~v0 ~v1 ~v2 v3 v4 v5 ~v6 ~v7 ~v8
  = du_run'45'allocB_1166 v3 v4 v5
du_run'45'allocB_1166 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run'45'allocB_1166 v0 v1 v2
  = if coe v0
      then coe
             du_one_312
             (coe
                MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_allocI_64 (coe v0)
                (coe v1) (coe v2))
             erased erased
      else coe du_run'45'alloc_740 (coe v1) (coe v2)
