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

module MAlonzo.Code.Once.CCC.Codegen.AllocExpandFree where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Empty
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Relation.Unary.All
import qualified MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpand
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun
import qualified MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep
import qualified MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Machine.Flat
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.CCC.Codegen.AllocExpandFree._.FlatState
d_FlatState_12 a0 = ()
-- Once.CCC.Codegen.AllocExpandFree._.block-base?
d_block'45'base'63'_16 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 -> Bool
d_block'45'base'63'_16 ~v0 = du_block'45'base'63'_16
du_block'45'base'63'_16 ::
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 -> Bool
du_block'45'base'63'_16
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_block'45'base'63'_1044
-- Once.CCC.Codegen.AllocExpandFree._.fetch
d_fetch_18 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
d_fetch_18 ~v0 = du_fetch_18
du_fetch_18 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760
du_fetch_18 = coe MAlonzo.Code.Once.CCC.Machine.Flat.du_fetch_306
-- Once.CCC.Codegen.AllocExpandFree._.flat-exec-instr
d_flat'45'exec'45'instr_20 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_flat'45'exec'45'instr_20 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_flat'45'exec'45'instr_2508
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.FlatState.falloc
d_falloc_24 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486
d_falloc_24 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.FlatState.fclosure
d_fclosure_26 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_fclosure_26 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.FlatState.flink
d_flink_28 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Maybe Integer
d_flink_28 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.FlatState.floc
d_floc_30 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100
d_floc_30 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.FlatState.fpc
d_fpc_32 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
d_fpc_32 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.FlatState.fret
d_fret_34 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> [Integer]
d_fret_34 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.FlatSteps
d_FlatSteps_38 a0 a1 a2 a3 a4 = ()
-- Once.CCC.Codegen.AllocExpandFree._.blk
d_blk_50 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_blk_50 ~v0 = du_blk_50
du_blk_50 ::
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_blk_50
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52
-- Once.CCC.Codegen.AllocExpandFree._.rec-loc
d_rec'45'loc_52 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
d_rec'45'loc_52 ~v0 = du_rec'45'loc_52
du_rec'45'loc_52 ::
  Integer -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38
du_rec'45'loc_52
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rec'45'loc_56
-- Once.CCC.Codegen.AllocExpandFree._.ref-of
d_ref'45'of_54 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 -> Integer
d_ref'45'of_54 ~v0 = du_ref'45'of_54
du_ref'45'of_54 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 -> Integer
du_ref'45'of_54
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_ref'45'of_10
-- Once.CCC.Codegen.AllocExpandFree._.cell-of
d_cell'45'of_62 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_cell'45'of_62 ~v0 = du_cell'45'of_62
du_cell'45'of_62 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_cell'45'of_62
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_cell'45'of_134
-- Once.CCC.Codegen.AllocExpandFree._.writeHeapMem
d_writeHeapMem_148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeHeapMem_148 ~v0 = du_writeHeapMem_148
du_writeHeapMem_148 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_writeHeapMem_148
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeHeapMem_1854
-- Once.CCC.Codegen.AllocExpandFree._.writeHeapMem-aux
d_writeHeapMem'45'aux_150 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_writeHeapMem'45'aux_150 ~v0 = du_writeHeapMem'45'aux_150
du_writeHeapMem'45'aux_150 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_writeHeapMem'45'aux_150 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeHeapMem'45'aux_1848 v2
      v3 v4
-- Once.CCC.Codegen.AllocExpandFree._.writeLoc
d_writeLoc_152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100
d_writeLoc_152 v0
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_writeLoc_1914 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree.inv4
d_inv4_164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_inv4_164 ~v0 v1 v2 v3 v4 ~v5 = du_inv4_164 v1 v2 v3 v4
du_inv4_164 ::
  Bool ->
  Bool -> Bool -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_inv4_164 v0 v1 v2 v3
  = coe
      seq (coe v0)
      (coe
         seq (coe v1)
         (coe
            seq (coe v2)
            (coe
               seq (coe v3)
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                     (coe
                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))))))
-- Once.CCC.Codegen.AllocExpandFree.not-t
d_not'45't_168 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_not'45't_168 = erased
-- Once.CCC.Codegen.AllocExpandFree.≡ᵇ-t
d_'8801''7495''45't_174 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45't_174 = erased
-- Once.CCC.Codegen.AllocExpandFree.Base
d_Base_192 a0 a1 a2 a3 = ()
newtype T_Base_192 = C_constructor_220 Integer
-- Once.CCC.Codegen.AllocExpandFree.Base.b-ref
d_b'45'ref_210 :: T_Base_192 -> Integer
d_b'45'ref_210 v0
  = case coe v0 of
      C_constructor_220 v1 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Base.b-ptr
d_b'45'ptr_212 ::
  T_Base_192 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_b'45'ptr_212 = erased
-- Once.CCC.Codegen.AllocExpandFree.Base.b-size
d_b'45'size_214 ::
  T_Base_192 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_b'45'size_214 = erased
-- Once.CCC.Codegen.AllocExpandFree.Base.b-pos
d_b'45'pos_216 ::
  T_Base_192 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_b'45'pos_216 = erased
-- Once.CCC.Codegen.AllocExpandFree.Base.b-live
d_b'45'live_218 ::
  T_Base_192 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_b'45'live_218 = erased
-- Once.CCC.Codegen.AllocExpandFree.base-of
d_base'45'of_228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Base_192
d_base'45'of_228 ~v0 ~v1 ~v2 v3 = du_base'45'of_228 v3
du_base'45'of_228 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Base_192
du_base'45'of_228 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Ptr_68 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
               -> coe (\ v4 -> MAlonzo.RTE.mazUnreachableError)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
               -> case coe v2 of
                    MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48 v3 v4
                      -> case coe v3 of
                           MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14 v5
                             -> coe (\ v6 -> coe C_constructor_220 v5)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Tag_70 v1
        -> coe (\ v2 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Lit_74 v1 v2 v3
        -> coe (\ v4 -> MAlonzo.RTE.mazUnreachableError)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_SV'45'Code_76 v1
        -> coe (\ v2 -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree._.i
d_i_244 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_i_244 ~v0 v1 v2 v3 v4 ~v5 = du_i_244 v1 v2 v3 v4
du_i_244 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_i_244 v0 v1 v2 v3
  = coe
      du_inv4_164 (coe eqInt (coe v3) (coe (0 :: Integer)))
      (coe
         eqInt
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_block'45'size_1632 v0 v2)
         (coe v1))
      (coe ltInt (coe (0 :: Integer)) (coe v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.d_not_22
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1634 v0 v2))
-- Once.CCC.Codegen.AllocExpandFree.hw-same
d_hw'45'same_270 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hw'45'same_270 = erased
-- Once.CCC.Codegen.AllocExpandFree._.go
d_go_284 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_284 = erased
-- Once.CCC.Codegen.AllocExpandFree.hw-other
d_hw'45'other_300 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hw'45'other_300 = erased
-- Once.CCC.Codegen.AllocExpandFree._.go
d_go_318 ::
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
d_go_318 = erased
-- Once.CCC.Codegen.AllocExpandFree.dyn-heap
d_dyn'45'heap_334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dyn'45'heap_334 = erased
-- Once.CCC.Codegen.AllocExpandFree.dyn-regs
d_dyn'45'regs_372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_LocState_1100 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dyn'45'regs_372 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.O
d_O_436 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_O_436 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
        ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_O_436 v2
du_O_436 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_O_436 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)
-- Once.CCC.Codegen.AllocExpandFree.Run.b₀
d_b'8320'_438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Bool
d_b'8320'_438 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_b'8320'_438 v2
du_b'8320'_438 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Bool
du_b'8320'_438 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.SMCore.d_out'45'ok_154
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
-- Once.CCC.Codegen.AllocExpandFree.Run.x₁
d_x'8321'_440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8321'_440 ~v0 ~v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_x'8321'_440 v2
du_x'8321'_440 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8321'_440 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_rec'45'put_124
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0))
         (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_w'45's1_24)
         (coe du_b'8320'_438 (coe v0)) (coe du_O_436 (coe v0)))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0))
      (coe
         addInt (coe (1 :: Integer))
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142 (coe v0))
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144 (coe v0))
-- Once.CCC.Codegen.AllocExpandFree.Run.x₂
d_x'8322'_442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8322'_442 ~v0 ~v1 v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_x'8322'_442 v2 v6
du_x'8322'_442 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8322'_442 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1136
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeReg_184
            (MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
               (coe
                  MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
                  (coe du_x'8321'_440 (coe v0))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58) v1)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1122
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8321'_440 (coe v0))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8321'_440 (coe v0))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1126
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8321'_440 (coe v0))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1128
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8321'_440 (coe v0))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1130
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8321'_440 (coe v0))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1132
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8321'_440 (coe v0))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1134
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8321'_440 (coe v0)))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136
         (coe du_x'8321'_440 (coe v0)))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138
            (coe du_x'8321'_440 (coe v0))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140
         (coe du_x'8321'_440 (coe v0)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142
         (coe du_x'8321'_440 (coe v0)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144
         (coe du_x'8321'_440 (coe v0)))
-- Once.CCC.Codegen.AllocExpandFree.Run.x₃
d_x'8323'_444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8323'_444 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_x'8323'_444 v2 v4 v6
du_x'8323'_444 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8323'_444 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeLocToHeap_1906
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
            (coe du_x'8322'_442 (coe v0) (coe v2)))
         (coe
            MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48
            (coe MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14 (coe v1))
            (coe (0 :: Integer)))
         (coe v2))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136
         (coe du_x'8322'_442 (coe v0) (coe v2)))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138
            (coe du_x'8322'_442 (coe v0) (coe v2))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140
         (coe du_x'8322'_442 (coe v0) (coe v2)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142
         (coe du_x'8322'_442 (coe v0) (coe v2)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144
         (coe du_x'8322'_442 (coe v0) (coe v2)))
-- Once.CCC.Codegen.AllocExpandFree.Run.x₄
d_x'8324'_446 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8324'_446 ~v0 ~v1 v2 ~v3 v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_x'8324'_446 v2 v4 v6
du_x'8324'_446 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8324'_446 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1136
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_mv'45'reg_370
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
               (coe
                  MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
                  (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56)
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1122
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1126
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1128
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1130
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1132
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1134
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2)))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136
         (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2)))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138
            (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140
         (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142
         (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144
         (coe du_x'8323'_444 (coe v0) (coe v1) (coe v2)))
-- Once.CCC.Codegen.AllocExpandFree.Run.x₅
d_x'8325'_448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8325'_448 ~v0 ~v1 v2 v3 v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_x'8325'_448 v2 v3 v4 v6
du_x'8325'_448 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8325'_448 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_writeLocToHeap_1906
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
            (coe du_x'8324'_446 (coe v0) (coe v2) (coe v3)))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_rec'45'loc_56
            (coe v1))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
               (coe
                  MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
                  (coe du_x'8324'_446 (coe v0) (coe v2) (coe v3))))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136
         (coe du_x'8324'_446 (coe v0) (coe v2) (coe v3)))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138
            (coe du_x'8324'_446 (coe v0) (coe v2) (coe v3))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140
         (coe du_x'8324'_446 (coe v0) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142
         (coe du_x'8324'_446 (coe v0) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144
         (coe du_x'8324'_446 (coe v0) (coe v2) (coe v3)))
-- Once.CCC.Codegen.AllocExpandFree.Run.x₆
d_x'8326'_450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8326'_450 ~v0 ~v1 v2 v3 v4 ~v5 v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
              ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_x'8326'_450 v2 v3 v4 v6
du_x'8326'_450 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8326'_450 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.C_mkFlatFull_146
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_mkLocState_1136
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_restore_140
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
               (coe
                  MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
                  (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3))))
            (coe du_b'8320'_438 (coe v0)) (coe du_O_436 (coe v0)))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_stackMem_1122
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_heapMem_1124
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_halted_1126
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_ev'45'log_1128
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_left_1130
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_faulted_1132
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3))))
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_rdead_1134
            (coe
               MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134
               (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3)))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136
         (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe
         addInt (coe (1 :: Integer))
         (coe
            MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138
            (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3))))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fret_140
         (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_fclosure_142
         (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.d_flink_144
         (coe du_x'8325'_448 (coe v0) (coe v1) (coe v2) (coe v3)))
-- Once.CCC.Codegen.AllocExpandFree.Run.rec≢
d_rec'8802'_456 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_rec'8802'_456 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.blk≢rec
d_blk'8802'rec_464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_blk'8802'rec_464 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.hd₁
d_hd'8321'_472 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hd'8321'_472 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.sc₅
d_sc'8325'_476 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sc'8325'_476 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.dd₅
d_dd'8325'_478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dd'8325'_478 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.run
d_run_484 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run_484 ~v0 ~v1 v2 v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12 ~v13
          ~v14 ~v15 ~v16 ~v17 ~v18 ~v19 ~v20
  = du_run_484 v2 v3
du_run_484 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run_484 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.du_FlatSteps'45''43''43'_1394
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_run'45'store'45'rec_334
         (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_w'45's1_24))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.du_FlatSteps'45''43''43'_1394
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_run'45'load'45'rec_384
            (coe v1))
         (coe
            MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.du_FlatSteps'45''43''43'_1394
            (coe
               MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_run'45'store'45'at0_486)
            (coe
               MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.du_FlatSteps'45''43''43'_1394
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_run'45'mov'45'out_460)
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.du_FlatSteps'45''43''43'_1394
                  (coe
                     MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_run'45'store'45'rec'45'live_358
                     (coe v1))
                  (coe
                     MAlonzo.Code.Once.CCC.Codegen.AllocExpandRun.du_run'45'load'45'saved_416
                     (coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_w'45's1_24)
                     (coe du_b'8320'_438 (coe v0)))))))
-- Once.CCC.Codegen.AllocExpandFree.Run.out-in
d_out'45'in_486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'in_486 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.out-head
d_out'45'head_488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'head_488 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.out-link
d_out'45'link_490 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'link_490 = erased
-- Once.CCC.Codegen.AllocExpandFree.Run.out-other
d_out'45'other_496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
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
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'other_496 = erased
-- Once.CCC.Codegen.AllocExpandFree.AE.freeMark
d_freeMark_622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (Integer -> Bool) -> Integer -> Bool
d_freeMark_622 ~v0 = du_freeMark_622
du_freeMark_622 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (Integer -> Bool) -> Integer -> Bool
du_freeMark_622
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_freeMark_5354
-- Once.CCC.Codegen.AllocExpandFree.AE.freeMem
d_freeMem_626 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_freeMem_626 ~v0 = du_freeMem_626
du_freeMem_626 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_freeMem_626
  = coe MAlonzo.Code.Once.CCC.Machine.SMCore.du_freeMem_5348
-- Once.CCC.Codegen.AllocExpandFree.mark-at
d_mark'45'at_794 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Bool) ->
  Integer ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mark'45'at_794 = erased
-- Once.CCC.Codegen.AllocExpandFree.≡ᵇ-refl
d_'8801''7495''45'refl_804 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'refl_804 = erased
-- Once.CCC.Codegen.AllocExpandFree.≡ᵇ-miss
d_'8801''7495''45'miss_812 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'miss_812 = erased
-- Once.CCC.Codegen.AllocExpandFree.split∨
d_split'8744'_836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_split'8744'_836 ~v0 v1 v2 ~v3 = du_split'8744'_836 v1 v2
du_split'8744'_836 ::
  Bool -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_split'8744'_836 v0 v1
  = coe
      seq (coe v0)
      (coe
         seq (coe v1)
         (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased erased))
-- Once.CCC.Codegen.AllocExpandFree.live-after
d_live'45'after_844 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_live'45'after_844 ~v0 v1 v2 v3 v4
  = du_live'45'after_844 v1 v2 v3 v4
du_live'45'after_844 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_live'45'after_844 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v4 v5
        -> case coe v5 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v6)
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe du_sp_862 (coe v0) (coe v1) (coe v2)))))
                    erased
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree._.sp
d_sp_862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_sp_862 ~v0 v1 v2 v3 ~v4 ~v5 ~v6 = du_sp_862 v1 v2 v3
du_sp_862 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer -> Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_sp_862 v0 v1 v2
  = coe
      du_split'8744'_836 (coe eqInt (coe v2) (coe v1))
      (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_freed_1634 v0 v2)
-- Once.CCC.Codegen.AllocExpandFree._.ne
d_ne_864 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_ne_864 = erased
-- Once.CCC.Codegen.AllocExpandFree._._.absurd
d_absurd_872 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_absurd_872 = erased
-- Once.CCC.Codegen.AllocExpandFree.live-before
d_live'45'before_882 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AllocState_1486 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_live'45'before_882 ~v0 ~v1 ~v2 ~v3 v4 ~v5
  = du_live'45'before_882 v4
du_live'45'before_882 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_live'45'before_882 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1)
                    (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) erased)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree._.Chain
d_Chain_902 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  [Integer] ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 -> ()
d_Chain_902 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel
d_Rel_904 a0 a1 a2 a3 a4 a5 = ()
-- Once.CCC.Codegen.AllocExpandFree._.Rel.lists
d_lists_912 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> [Integer]
d_lists_912 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-below
d_r'45'below_914 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r'45'below_914 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'below_376
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-clo
d_r'45'clo_916 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'clo_916 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-csize
d_r'45'csize_918 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'csize_918 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'csize_436
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-frame
d_r'45'frame_920 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'frame_920 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-heads
d_r'45'heads_922 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_r'45'heads_922 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'heads_390
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-inj
d_r'45'inj_924 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'inj_924 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-lbelow
d_r'45'lbelow_926 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lbelow_926 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lbelow_402
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-link
d_r'45'link_928 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'link_928 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-loc
d_r'45'loc_930 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.T_LRel_394
d_r'45'loc_930 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'loc_366
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-lone
d_r'45'lone_932 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'lone_932 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-lpos
d_r'45'lpos_934 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lpos_934 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lpos_396
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-lsize
d_r'45'lsize_936 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'lsize_936 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lsize_444
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-luniq
d_r'45'luniq_938 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_r'45'luniq_938 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'luniq_406
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-marks
d_r'45'marks_940 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'marks_940 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-next
d_r'45'next_942 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'next_942 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'next_416
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-next-slot
d_r'45'next'45'slot_944 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'next'45'slot_944 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-nofree
d_r'45'nofree_946 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'nofree_946 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-not-free
d_r'45'not'45'free_948 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_r'45'not'45'free_948 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-pc
d_r'45'pc_950 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'pc_950 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-pfresh
d_r'45'pfresh_952 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'pfresh_952 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-pnext
d_r'45'pnext_954 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'pnext_954 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'pnext_418
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-rec0
d_r'45'rec0_956 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'rec0_956 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-ret
d_r'45'ret_958 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'ret_958 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-saved
d_r'45'saved_960 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'saved_960 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-size
d_r'45'size_962 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'size_962 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'size_372
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-slots
d_r'45'slots_964 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'slots_964 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-unsized
d_r'45'unsized_966 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_r'45'unsized_966 = erased
-- Once.CCC.Codegen.AllocExpandFree._.Rel.r-ρbelow
d_r'45'ρbelow_968 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_r'45'ρbelow_968 v0
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'ρbelow_426
      (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.Rel.ρ
d_ρ_970 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> Integer
d_ρ_970 v0
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree._.straight-at
d_straight'45'at_1090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_straight'45'at_1090 v0
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_straight'45'at_1268 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree.Step.E
d_E_1122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
d_E_1122 ~v0 v1 v2 ~v3 ~v4 ~v5 ~v6 ~v7 = du_E_1122 v1 v2
du_E_1122 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760]
du_E_1122 v0 v1
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_expand_256 v0 v1
-- Once.CCC.Codegen.AllocExpandFree.Step.succ-of
d_succ'45'of_1130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_succ'45'of_1130 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10
  = du_succ'45'of_1130 v9
du_succ'45'of_1130 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_succ'45'of_1130 v0
  = let v1 = subInt (coe v0) (coe (1 :: Integer)) in
    coe
      (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v1) erased)
-- Once.CCC.Codegen.AllocExpandFree.Step.freed-live
d_freed'45'live_1144 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> T_Base_192 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_freed'45'live_1144 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10
                     ~v11 v12
  = du_freed'45'live_1144 v8 v12
du_freed'45'live_1144 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  T_Base_192 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_freed'45'live_1144 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_pos_1164 (coe v1))
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe du_below_1184 (coe v0) (coe v1)) erased)
-- Once.CCC.Codegen.AllocExpandFree.Step._.k>0
d_k'62'0_1158 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> T_Base_192 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_k'62'0_1158 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12
  = du_k'62'0_1158
du_k'62'0_1158 :: MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_k'62'0_1158
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
      (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpandFree.Step._.pos
d_pos_1164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> T_Base_192 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_pos_1164 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 v12
  = du_pos_1164 v12
du_pos_1164 ::
  T_Base_192 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_pos_1164 v0 = coe du_nz_1172 (coe d_b'45'ref_210 (coe v0))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.nz
d_nz_1172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  T_Base_192 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_nz_1172 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11 ~v12
          v13 ~v14
  = du_nz_1172 v13
du_nz_1172 :: Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_nz_1172 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12
      _ -> coe
             MAlonzo.Code.Data.Nat.Base.C_s'8804's_34
             (coe MAlonzo.Code.Data.Nat.Base.C_z'8804'n_26)
-- Once.CCC.Codegen.AllocExpandFree.Step._.below
d_below_1184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> T_Base_192 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_below_1184 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 v12
  = du_below_1184 v8 v12
du_below_1184 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  T_Base_192 -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_below_1184 v0 v1
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'8816''8658''62'_3032
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1630
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0)))
      (coe d_b'45'ref_210 (coe v1))
-- Once.CCC.Codegen.AllocExpandFree.Step.push-at
d_push'45'at_1194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Integer -> [Integer] -> [Integer]
d_push'45'at_1194 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 v11
                  v12
  = du_push'45'at_1194 v10 v11 v12
du_push'45'at_1194 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Integer -> [Integer] -> [Integer]
du_push'45'at_1194 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v1) (coe v2))
             else coe seq (coe v4) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Step.push-mem
d_push'45'mem_1216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Integer ->
  [Integer] ->
  Integer ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_push'45'mem_1216 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11
                   ~v12 ~v13 v14
  = du_push'45'mem_1216 v10 v14
du_push'45'mem_1216 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_push'45'mem_1216 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then case coe v3 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v4
                      -> case coe v1 of
                           MAlonzo.Code.Data.List.Relation.Unary.Any.C_here_46 v7
                             -> coe
                                  MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38
                                  (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v4) erased)
                           MAlonzo.Code.Data.List.Relation.Unary.Any.C_there_54 v7
                             -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v7)
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v3)
                    (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Step.free-hit
d_free'45'hit_1248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_free'45'hit_1248 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._.go
d_go_1264 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1264 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step.free-miss
d_free'45'miss_1274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_free'45'miss_1274 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step.step-free
d_step'45'free_1294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step'45'free_1294 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11
                    ~v12 ~v13 ~v14
  = du_step'45'free_1294 v1 v6 v8 v9 v10 v11
du_step'45'free_1294 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_step'45'free_1294 v0 v1 v2 v3 v4 v5
  = coe
      du_go_1320 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4) (coe v5)
      (coe
         MAlonzo.Code.Once.CCC.Machine.Flat.du_block'45'base'63'_1044
         (coe v5)
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
            (coe
               MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
               (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v2)))
            (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
         (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v2)))
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.d_in1'45'ok_152
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v2))))
-- Once.CCC.Codegen.AllocExpandFree.Step._.go
d_go_1320 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_go_1320 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 ~v12 ~v13
          ~v14 v15 v16 ~v17 ~v18 ~v19
  = du_go_1320 v1 v6 v8 v9 v10 v11 v15 v16
du_go_1320 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> Bool -> Bool -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_go_1320 v0 v1 v2 v3 v4 v5 v6 v7
  = coe
      seq (coe v6)
      (coe
         seq (coe v7)
         (coe
            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
            (coe
               du_x'8326'_450 (coe v3) (coe du_h_1338 (coe v0) (coe v5))
               (coe
                  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
                  (coe du_r_1332 (coe v2)))
               (coe du_v'8320'_1380 (coe v0) (coe v1) (coe v4) (coe v5)))
            (coe
               MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
               (coe du_run_484 (coe v3) (coe du_h_1338 (coe v0) (coe v5)))
               (coe
                  du_R'8242'_1606 (coe v0) (coe v1) (coe v2) (coe v4) (coe v5)))))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.B
d_B_1330 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> T_Base_192
d_B_1330 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17
  = du_B_1330 v8
du_B_1330 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> T_Base_192
du_B_1330 v0
  = coe
      du_base'45'of_228
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.du_readReg_172
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_regs_1120
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_floc_134 (coe v0)))
         (coe MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56))
      erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.r
d_r_1332 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_r_1332 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17
  = du_r_1332 v8
du_r_1332 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
du_r_1332 v0 = coe d_b'45'ref_210 (coe du_B_1330 (coe v0))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.lv
d_lv_1334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_lv_1334 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17
  = du_lv_1334 v8
du_lv_1334 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_lv_1334 v0
  = coe du_freed'45'live_1144 (coe v0) (coe du_B_1330 (coe v0))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.c₀
d_c'8320'_1336 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_c'8320'_1336 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_c'8320'_1336 v1 v11
du_c'8320'_1336 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> Integer
du_c'8320'_1336 v0 v1
  = coe MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_cls_18 v0 v1
-- Once.CCC.Codegen.AllocExpandFree.Step._._.h
d_h_1338 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_h_1338 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17
  = du_h_1338 v1 v11
du_h_1338 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  Integer -> Integer
du_h_1338 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpand.d_head'45'word_28
      (coe du_c'8320'_1336 (coe v0) (coe v1))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.pc
d_pc_1340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_pc_1340 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17
  = du_pc_1340 v8
du_pc_1340 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
du_pc_1340 v0
  = coe MAlonzo.Code.Once.CCC.Machine.Flat.d_fpc_138 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.fe
d_fe_1346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_fe_1346 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.f0
d_f0_1358 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f0_1358 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.f1
d_f1_1360 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f1_1360 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.f2
d_f2_1362 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f2_1362 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.f3
d_f3_1364 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f3_1364 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.f4
d_f4_1366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f4_1366 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.f5
d_f5_1368 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_f5_1368 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.hg
d_hg_1370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hg_1370 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.rb
d_rb_1372 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_rb_1372 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 ~v11 ~v12 ~v13
          ~v14 ~v15 ~v16 ~v17
  = du_rb_1372 v8 v10
du_rb_1372 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_rb_1372 v0 v1
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'below_376 v1
      (coe du_r_1332 (coe v0)) (coe du_lv_1334 (coe v0))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.n
d_n_1374 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Integer
d_n_1374 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17
  = du_n_1374 v9
du_n_1374 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Integer
du_n_1374 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe
         du_succ'45'of_1130
         (coe
            MAlonzo.Code.Once.CCC.Machine.SMCore.d_next'45'heap'45'ref_1630
            (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0))))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.nx
d_nx_1376 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nx_1376 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.hds
d_hds_1378 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hds_1378 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 v10 v11 ~v12 ~v13
           ~v14 ~v15 ~v16 ~v17
  = du_hds_1378 v1 v6 v10 v11
du_hds_1378 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hds_1378 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'heads_390 v2
      (coe du_c'8320'_1336 (coe v0) (coe v3)) (coe v1 v3)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.v₀
d_v'8320'_1380 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_v'8320'_1380 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 ~v9 v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_v'8320'_1380 v1 v6 v10 v11
du_v'8320'_1380 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_v'8320'_1380 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
      (coe du_hds_1378 (coe v0) (coe v1) (coe v2) (coe v3))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.hd
d_hd_1382 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hd_1382 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.inx
d_inx_1384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inx_1384 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.iog
d_iog_1386 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_iog_1386 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.b≢0
d_b'8802'0_1388 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_b'8802'0_1388 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.ib
d_ib_1392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ib_1392 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.k>0
d_k'62'0_1398 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_k'62'0_1398 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
              ~v12 ~v13 ~v14 ~v15 ~v16 ~v17
  = du_k'62'0_1398
du_k'62'0_1398 :: MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_k'62'0_1398
  = coe
      MAlonzo.Code.Data.Nat.Properties.du_'60''7495''8658''60'_2824
      (coe (0 :: Integer))
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.of-T
d_of'45'T_1406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool -> AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_of'45'T_1406 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.O
d_O_1416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
d_O_1416 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11 ~v12 ~v13
         ~v14 ~v15 ~v16 ~v17
  = du_O_1416 v9
du_O_1416 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64
du_O_1416 v0 = coe du_O_436 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.b₀
d_b'8320'_1418 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> Bool
d_b'8320'_1418 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11
               ~v12 ~v13 ~v14 ~v15 ~v16 ~v17
  = du_b'8320'_1418 v9
du_b'8320'_1418 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 -> Bool
du_b'8320'_1418 v0 = coe du_b'8320'_438 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.dd₅
d_dd'8325'_1420 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_dd'8325'_1420 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.hd₁
d_hd'8321'_1422 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_hd'8321'_1422 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.out-head
d_out'45'head_1424 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'head_1424 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.out-in
d_out'45'in_1426 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'in_1426 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.out-link
d_out'45'link_1428 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'link_1428 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.out-other
d_out'45'other_1430 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out'45'other_1430 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.run
d_run_1432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
d_run_1432 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 v11 ~v12 ~v13
           ~v14 ~v15 ~v16 ~v17
  = du_run_1432 v1 v9 v11
du_run_1432 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Codegen.FlatStepLemmas.T_FlatSteps_486
du_run_1432 v0 v1 v2
  = coe du_run_484 (coe v1) (coe du_h_1338 (coe v0) (coe v2))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.sc₅
d_sc'8325'_1434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sc'8325'_1434 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.x₁
d_x'8321'_1436 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8321'_1436 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 v9 ~v10 ~v11
               ~v12 ~v13 ~v14 ~v15 ~v16 ~v17
  = du_x'8321'_1436 v9
du_x'8321'_1436 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8321'_1436 v0 = coe du_x'8321'_440 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.x₂
d_x'8322'_1438 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8322'_1438 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 ~v8 v9 v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_x'8322'_1438 v1 v6 v9 v10 v11
du_x'8322'_1438 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8322'_1438 v0 v1 v2 v3 v4
  = coe
      du_x'8322'_442 (coe v2)
      (coe du_v'8320'_1380 (coe v0) (coe v1) (coe v3) (coe v4))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.x₃
d_x'8323'_1440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8323'_1440 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_x'8323'_1440 v1 v6 v8 v9 v10 v11
du_x'8323'_1440 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8323'_1440 v0 v1 v2 v3 v4 v5
  = coe
      du_x'8323'_444 (coe v3)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
         (coe du_r_1332 (coe v2)))
      (coe du_v'8320'_1380 (coe v0) (coe v1) (coe v4) (coe v5))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.x₄
d_x'8324'_1442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8324'_1442 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_x'8324'_1442 v1 v6 v8 v9 v10 v11
du_x'8324'_1442 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8324'_1442 v0 v1 v2 v3 v4 v5
  = coe
      du_x'8324'_446 (coe v3)
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
         (coe du_r_1332 (coe v2)))
      (coe du_v'8320'_1380 (coe v0) (coe v1) (coe v4) (coe v5))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.x₅
d_x'8325'_1444 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8325'_1444 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_x'8325'_1444 v1 v6 v8 v9 v10 v11
du_x'8325'_1444 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8325'_1444 v0 v1 v2 v3 v4 v5
  = coe
      du_x'8325'_448 (coe v3) (coe du_h_1338 (coe v0) (coe v5))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
         (coe du_r_1332 (coe v2)))
      (coe du_v'8320'_1380 (coe v0) (coe v1) (coe v4) (coe v5))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.RR.x₆
d_x'8326'_1446 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_x'8326'_1446 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_x'8326'_1446 v1 v6 v8 v9 v10 v11
du_x'8326'_1446 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_x'8326'_1446 v0 v1 v2 v3 v4 v5
  = coe
      du_x'8326'_450 (coe v3) (coe du_h_1338 (coe v0) (coe v5))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
         (coe du_r_1332 (coe v2)))
      (coe du_v'8320'_1380 (coe v0) (coe v1) (coe v4) (coe v5))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.G
d_G_1448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_G_1448 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 v9 v10 v11 ~v12 ~v13 ~v14
         ~v15 ~v16 ~v17
  = du_G_1448 v1 v6 v8 v9 v10 v11
du_G_1448 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_G_1448 v0 v1 v2 v3 v4 v5
  = coe
      du_x'8326'_450 (coe v3) (coe du_h_1338 (coe v0) (coe v5))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v4
         (coe du_r_1332 (coe v2)))
      (coe du_v'8320'_1380 (coe v0) (coe v1) (coe v4) (coe v5))
-- Once.CCC.Codegen.AllocExpandFree.Step._._.fs′
d_fs'8242'_1450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
d_fs'8242'_1450 v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 v11 ~v12
                ~v13 ~v14 ~v15 ~v16 ~v17
  = du_fs'8242'_1450 v0 v8 v11
du_fs'8242'_1450 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer -> MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120
du_fs'8242'_1450 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Machine.Flat.d_straight'45'go_1262 (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3782
         (coe v2))
      (coe v1)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.to′
d_to'8242'_1456 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_to'8242'_1456 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 ~v10 ~v11
                ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19
  = du_to'8242'_1456 v8 v18 v19
du_to'8242'_1456 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_to'8242'_1456 v0 v1 v2
  = coe
      du_live'45'after_844
      (coe MAlonzo.Code.Once.CCC.Machine.Flat.d_falloc_136 (coe v0))
      (coe du_r_1332 (coe v0)) (coe v1) (coe v2)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.fro′
d_fro'8242'_1466 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_fro'8242'_1466 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 ~v10 ~v11
                 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 ~v18 v19 ~v20
  = du_fro'8242'_1466 v19
du_fro'8242'_1466 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_fro'8242'_1466 v0 = coe du_live'45'before_882 (coe v0)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.heap′
d_heap'8242'_1478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_heap'8242'_1478 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.inj′
d_inj'8242'_1488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inj'8242'_1488 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.ref≢
d_ref'8802'_1502 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_ref'8802'_1502 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.blk≢
d_blk'8802'_1514 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_blk'8802'_1514 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.kept
d_kept_1524 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_kept_1524 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.lists′
d_lists'8242'_1532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> [Integer]
d_lists'8242'_1532 ~v0 v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 v11
                   ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 v18
  = du_lists'8242'_1532 v1 v8 v10 v11 v18
du_lists'8242'_1532 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> Integer -> [Integer]
du_lists'8242'_1532 v0 v1 v2 v3 v4
  = coe
      du_push'45'at_1194
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v4)
         (coe du_c'8320'_1336 (coe v0) (coe v3)))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v2
         (coe du_r_1332 (coe v1)))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v2 v4)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.chain-kept
d_chain'45'kept_1540 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  AgdaAny -> AgdaAny
d_chain'45'kept_1540 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
                     ~v11 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 v18 ~v19 v20
  = du_chain'45'kept_1540 v10 v18 v20
du_chain'45'kept_1540 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> AgdaAny -> AgdaAny
du_chain'45'kept_1540 v0 v1 v2
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.du_chain'45'frame_174
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v0 v1)
      (coe v2)
-- Once.CCC.Codegen.AllocExpandFree.Step._._.heads′
d_heads'8242'_1558 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_heads'8242'_1558 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11
                   ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19
  = du_heads'8242'_1558 v1 v6 v8 v10 v11 v18 v19
du_heads'8242'_1558 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_heads'8242'_1558 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_hd'8242'_1572 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
      (coe v5) (coe v6)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v5)
         (coe du_c'8320'_1336 (coe v0) (coe v4)))
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.hd′
d_hd'8242'_1572 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_hd'8242'_1572 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 ~v12
                ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19 v20
  = du_hd'8242'_1572 v1 v6 v8 v10 v11 v18 v19 v20
du_hd'8242'_1572 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_hd'8242'_1572 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v8 v9
        -> if coe v8
             then coe
                    seq (coe v9)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe
                          MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_blk_52
                          (coe
                             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 v3
                             (coe du_r_1332 (coe v2))))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                             (coe
                                MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                (coe du_v'8320'_1380 (coe v0) (coe v1) (coe v3) (coe v4))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                                   (coe
                                      du_chain'45'kept_1540 (coe v3)
                                      (coe du_c'8320'_1336 (coe v0) (coe v4))
                                      (coe
                                         MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                         (coe
                                            MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                                            (coe
                                               du_hds_1378 (coe v0) (coe v1) (coe v3)
                                               (coe v4))))))))))
             else coe
                    seq (coe v9)
                    (coe
                       du_old_1584 (coe v3) (coe v5)
                       (coe
                          MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'heads_390 v3 v5
                          v6))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Step._._._._.old
d_old_1584 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_old_1584 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
           ~v13 ~v14 ~v15 ~v16 ~v17 v18 ~v19 ~v20 v21
  = du_old_1584 v10 v18 v21
du_old_1584 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_old_1584 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 erased
                       (coe du_chain'45'kept_1540 (coe v0) (coe v1) (coe v6)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Step._._._._._.suc-inj
d_suc'45'inj_1600 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_suc'45'inj_1600 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._.R′
d_R'8242'_1606 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224
d_R'8242'_1606 ~v0 v1 ~v2 ~v3 ~v4 ~v5 v6 ~v7 v8 ~v9 v10 v11 ~v12
               ~v13 ~v14 ~v15 ~v16 ~v17
  = du_R'8242'_1606 v1 v6 v8 v10 v11
du_R'8242'_1606 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224
du_R'8242'_1606 v0 v1 v2 v3 v4
  = coe
      MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.C_constructor_450
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_ρ_340 (coe v3))
      (coe du_lists'8242'_1532 (coe v0) (coe v2) (coe v3) (coe v4))
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.C_constructor_460
         (\ v5 v6 v7 -> coe du_live'8242'_1700 (coe v2) (coe v3) v5 v6))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'size_372
         (coe v3))
      (\ v5 v6 ->
         coe
           MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'below_376 v3 v5
           (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
              (coe du_to'8242'_1456 (coe v2) (coe v5) (coe v6))))
      (coe
         du_heads'8242'_1558 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4))
      (\ v5 v6 v7 ->
         coe
           du_lpos_1756 (coe v2) (coe v3) (coe v5) (coe v6)
           (coe
              du_push'45'mem_1216
              (coe
                 MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v5)
                 (coe du_c'8320'_1336 (coe v0) (coe v4)))
              (coe v7)))
      (\ v5 v6 v7 ->
         coe
           du_lbelow_1616 (coe v2) (coe v3) (coe v5) (coe v6)
           (coe
              du_push'45'mem_1216
              (coe
                 MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v5)
                 (coe du_c'8320'_1336 (coe v0) (coe v4)))
              (coe v7)))
      (\ v5 ->
         coe
           du_luniq_1646 (coe v3) (coe v5)
           (coe
              MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v5)
              (coe du_c'8320'_1336 (coe v0) (coe v4))))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'next_416
         (coe v3))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'pnext_418
         (coe v3))
      (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'ρbelow_426
         (coe v3))
      (\ v5 v6 ->
         coe
           MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'csize_436 v3 v5
           (MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
              (coe du_to'8242'_1456 (coe v2) (coe v5) (coe v6))))
      (\ v5 v6 v7 v8 v9 v10 ->
         coe
           du_lsize_1774 (coe v2) (coe v3) (coe v5) (coe v6)
           (coe
              du_push'45'mem_1216
              (coe
                 MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v5)
                 (coe du_c'8320'_1336 (coe v0) (coe v4)))
              (coe v7))
           v8 v9)
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.lbelow
d_lbelow_1616 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lbelow_1616 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 ~v11 ~v12
              ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19 v20
  = du_lbelow_1616 v8 v10 v18 v19 v20
du_lbelow_1616 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lbelow_1616 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
        -> coe
             seq (coe v5)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                (coe du_rb_1372 (coe v0) (coe v1)))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lbelow_402 v1
             v2 v3 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.off-lists
d_off'45'lists_1632 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
d_off'45'lists_1632 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10
                    ~v11 ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 v18
  = du_off'45'lists_1632 v10 v18
du_off'45'lists_1632 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer -> MAlonzo.Code.Data.List.Relation.Unary.All.T_All_44
du_off'45'lists_1632 v0 v1
  = coe
      MAlonzo.Code.Data.List.Relation.Unary.All.du_tabulate_266
      (coe
         MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_lists_342 v0 v1)
      erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.luniq
d_luniq_1646 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
d_luniq_1646 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
             ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19
  = du_luniq_1646 v10 v18 v19
du_luniq_1646 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.T_AllPairs_20
du_luniq_1646 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe
                       MAlonzo.Code.Data.List.Relation.Unary.AllPairs.Core.C__'8759'__28
                       (coe du_off'45'lists_1632 (coe v0) (coe v1))
                       (coe
                          MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'luniq_406 v0
                          v1))
             else coe
                    seq (coe v4)
                    (coe
                       MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'luniq_406 v0
                       v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.lone
d_lone_1658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_lone_1658 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.live′
d_live'8242'_1700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_live'8242'_1700 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 ~v11
                  ~v12 ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19 ~v20
  = du_live'8242'_1700 v8 v10 v18 v19
du_live'8242'_1700 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_live'8242'_1700 v0 v1 v2 v3
  = coe
      du_by_1712 (coe v1) (coe v2) (coe v3)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
         (coe
            MAlonzo.Code.Once.CCC.Codegen.AllocExpandRen.du_ref'45'of_10
            (coe v2))
         (coe du_r_1332 (coe v0)))
-- Once.CCC.Codegen.AllocExpandFree.Step._._._._.by
d_by_1712 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_by_1712 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 ~v8 ~v9 v10 ~v11 ~v12
          ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19 ~v20 v21
  = du_by_1712 v10 v18 v19 v21
du_by_1712 ::
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_by_1712 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then coe
                    seq (coe v5) (coe MAlonzo.Code.Data.Empty.du_'8869''45'elim_12)
             else coe
                    seq (coe v5)
                    (coe
                       du_fro'8242'_1466
                       (coe
                          MAlonzo.Code.Once.CCC.Codegen.AllocExpandStep.d_l'45'live_446
                          (MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'loc_366
                             (coe v0))
                          v1 v2 erased))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Step._._._._._.nothing≢
d_nothing'8802'_1720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_nothing'8802'_1720 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.nfree
d_nfree_1730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_nfree_1730 = erased
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.lpos
d_lpos_1756 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lpos_1756 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 ~v11 ~v12
            ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19 v20
  = du_lpos_1756 v8 v10 v18 v19 v20
du_lpos_1756 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lpos_1756 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v5
        -> coe
             seq (coe v5)
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_rb_1372 (coe v0) (coe v1)))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v5
        -> coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lpos_396 v1 v2
             v3 v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Codegen.AllocExpandFree.Step._._._.lsize
d_lsize_1774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpand.T_Classes_8 ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  (Integer -> ()) ->
  (Integer ->
   Integer ->
   AgdaAny ->
   AgdaAny ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22) ->
  (Integer ->
   Integer ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 -> AgdaAny) ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer ->
  AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_lsize_1774 ~v0 ~v1 ~v2 ~v3 ~v4 ~v5 ~v6 ~v7 v8 ~v9 v10 ~v11 ~v12
             ~v13 ~v14 ~v15 ~v16 ~v17 v18 v19 v20 v21 v22 ~v23
  = du_lsize_1774 v8 v10 v18 v19 v20 v21 v22
du_lsize_1774 ::
  MAlonzo.Code.Once.CCC.Machine.Flat.T_FlatState_120 ->
  MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.T_Rel_224 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_lsize_1774 v0 v1 v2 v3 v4 v5 v6
  = case coe v4 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
        -> coe
             seq (coe v7)
             (coe
                MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'csize_436 v1
                (coe du_r_1332 (coe v0)) (coe du_lv_1334 (coe v0)))
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
        -> coe
             MAlonzo.Code.Once.CCC.Codegen.AllocExpandRel.d_r'45'lsize_444 v1 v2
             v3 v7 v5 v6 erased
      _ -> MAlonzo.RTE.mazUnreachableError
