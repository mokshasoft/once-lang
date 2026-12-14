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

module MAlonzo.Code.Once.CCC.Machine.SMCore where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Nat
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.Unit
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.Irrelevant
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.List.Relation.Unary.Any
import qualified MAlonzo.Code.Data.Maybe.Base
import qualified MAlonzo.Code.Data.Nat.Base
import qualified MAlonzo.Code.Data.Nat.Properties
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.Allocator.AbstractInstance
import qualified MAlonzo.Code.Once.Arith.CmpOp
import qualified MAlonzo.Code.Once.CCC.FrameSemantics
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.Locations
import qualified MAlonzo.Code.Once.Contract
import qualified MAlonzo.Code.Once.Float.Word
import qualified MAlonzo.Code.Once.IR.Semantics.Boundary
import qualified MAlonzo.Code.Once.IR.Semantics.Event
import qualified MAlonzo.Code.Once.IR.Semantics.Trace
import qualified MAlonzo.Code.Once.Memory.HeapAddress
import qualified MAlonzo.Code.Once.Res
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Numerics
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Spec.Word
import qualified MAlonzo.Code.Once.Type
import qualified MAlonzo.Code.Relation.Nullary.Decidable.Core
import qualified MAlonzo.Code.Relation.Nullary.Reflects

-- Once.CCC.Machine.SMCore.HeapRegion
d_HeapRegion_16 = ()
data T_HeapRegion_16
  = C_heap'45'region_26 MAlonzo.Code.Once.Memory.HeapAddress.T_HeapRef_8
                        Integer
-- Once.CCC.Machine.SMCore.HeapRegion.region-ref
d_region'45'ref_22 ::
  T_HeapRegion_16 -> MAlonzo.Code.Once.Memory.HeapAddress.T_HeapRef_8
d_region'45'ref_22 v0
  = case coe v0 of
      C_heap'45'region_26 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.HeapRegion.region-size
d_region'45'size_24 :: T_HeapRegion_16 -> Integer
d_region'45'size_24 v0
  = case coe v0 of
      C_heap'45'region_26 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.InRegion
d_InRegion_28 a0 a1 = ()
newtype T_InRegion_28
  = C_in'45'region_36 MAlonzo.Code.Data.Nat.Base.T__'8804'__22
-- Once.CCC.Machine.SMCore.HeapOwnership
d_HeapOwnership_38 :: ()
d_HeapOwnership_38 = erased
-- Once.CCC.Machine.SMCore.OutsideOwned
d_OutsideOwned_40 a0 a1 = ()
data T_OutsideOwned_40
  = C_outside'45'nil_44 |
    C_outside'45'cons_52 MAlonzo.Code.Data.Sum.Base.T__'8846'__30
                         T_OutsideOwned_40
-- Once.CCC.Machine.SMCore.AbstractReg
d_AbstractReg_54 = ()
data T_AbstractReg_54 = C_Input1_56 | C_Output_58 | C_Gp_60 Integer
-- Once.CCC.Machine.SMCore.StoredValue
d_StoredValue_64 a0 = ()
data T_StoredValue_64
  = C_SV'45'Ptr_68 MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 |
    C_SV'45'Tag_70 Integer |
    C_SV'45'Lit_74 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                   MAlonzo.Code.Once.Type.T_FitsInReg_24 AgdaAny |
    C_SV'45'Code_76 MAlonzo.Code.Once.CCC.Label.T_LabelId_6
-- Once.CCC.Machine.SMCore.sucLoc
d_sucLoc_80 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_sucLoc_80 ~v0 v1 = du_sucLoc_80 v1
du_sucLoc_80 ::
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_sucLoc_80 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 (coe v1)
             (coe addInt (coe (1 :: Integer)) (coe v2))
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v1
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
             (coe MAlonzo.Code.Once.Memory.HeapAddress.d_sucHL_84 (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.offsetLoc
d_offsetLoc_90 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_offsetLoc_90 ~v0 v1 v2 = du_offsetLoc_90 v1 v2
du_offsetLoc_90 ::
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_offsetLoc_90 v0 v1
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 (coe v2)
             (coe addInt (coe v1) (coe v3))
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
             (coe
                MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90 (coe v2)
                (coe v1))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.StackMem
d_StackMem_104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_StackMem_104 = erased
-- Once.CCC.Machine.SMCore.HeapMem
d_HeapMem_110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 -> ()
d_HeapMem_110 = erased
-- Once.CCC.Machine.SMCore.gp-inj
d_gp'45'inj_118 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'inj_118 = erased
-- Once.CCC.Machine.SMCore._≟R_
d__'8799'R__120 ::
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d__'8799'R__120 v0 v1
  = case coe v0 of
      C_Input1_56
        -> case coe v1 of
             C_Input1_56
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased)
             C_Output_58
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C_Gp_60 v2
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Output_58
        -> case coe v1 of
             C_Input1_56
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C_Output_58
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 erased)
             C_Gp_60 v2
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_Gp_60 v2
        -> case coe v1 of
             C_Input1_56
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C_Output_58
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32
                    (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                    (coe MAlonzo.Code.Relation.Nullary.Reflects.C_of'8319'_26)
             C_Gp_60 v3
               -> coe
                    MAlonzo.Code.Relation.Nullary.Decidable.Core.du_map'8242'_178
                    erased erased
                    (coe
                       MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers
d_Registers_128 a0 = ()
data T_Registers_128
  = C_mkRegs_156 T_StoredValue_64 T_StoredValue_64
                 (Integer -> T_StoredValue_64) (Integer -> Bool) Bool Bool
-- Once.CCC.Machine.SMCore.Registers.input1
d_input1_144 :: T_Registers_128 -> T_StoredValue_64
d_input1_144 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.output
d_output_146 :: T_Registers_128 -> T_StoredValue_64
d_output_146 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.gp
d_gp_148 :: T_Registers_128 -> Integer -> T_StoredValue_64
d_gp_148 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.gp-ok
d_gp'45'ok_150 :: T_Registers_128 -> Integer -> Bool
d_gp'45'ok_150 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.in1-ok
d_in1'45'ok_152 :: T_Registers_128 -> Bool
d_in1'45'ok_152 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Registers.out-ok
d_out'45'ok_154 :: T_Registers_128 -> Bool
d_out'45'ok_154 v0
  = case coe v0 of
      C_mkRegs_156 v1 v2 v3 v4 v5 v6 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.gp-upd
d_gp'45'upd_160 ::
  () ->
  Integer -> AgdaAny -> (Integer -> AgdaAny) -> Integer -> AgdaAny
d_gp'45'upd_160 ~v0 v1 v2 v3 v4 = du_gp'45'upd_160 v1 v2 v3 v4
du_gp'45'upd_160 ::
  Integer -> AgdaAny -> (Integer -> AgdaAny) -> Integer -> AgdaAny
du_gp'45'upd_160 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe eqInt (coe v3) (coe v0)) (coe v1) (coe v2 v3)
-- Once.CCC.Machine.SMCore.readReg
d_readReg_172 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_AbstractReg_54 -> T_StoredValue_64
d_readReg_172 ~v0 v1 v2 = du_readReg_172 v1 v2
du_readReg_172 ::
  T_Registers_128 -> T_AbstractReg_54 -> T_StoredValue_64
du_readReg_172 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe d_input1_144 (coe v0)
      C_Output_58 -> coe d_output_146 (coe v0)
      C_Gp_60 v2 -> coe d_gp_148 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.writeReg
d_writeReg_184 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 -> T_StoredValue_64 -> T_Registers_128
d_writeReg_184 ~v0 v1 v2 = du_writeReg_184 v1 v2
du_writeReg_184 ::
  T_Registers_128 ->
  T_AbstractReg_54 -> T_StoredValue_64 -> T_Registers_128
du_writeReg_184 v0 v1
  = case coe v1 of
      C_Input1_56
        -> coe
             (\ v2 ->
                coe
                  C_mkRegs_156 (coe v2) (coe d_output_146 (coe v0))
                  (coe d_gp_148 (coe v0)) (coe d_gp'45'ok_150 (coe v0))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_out'45'ok_154 (coe v0)))
      C_Output_58
        -> coe
             (\ v2 ->
                coe
                  C_mkRegs_156 (coe d_input1_144 (coe v0)) (coe v2)
                  (coe d_gp_148 (coe v0)) (coe d_gp'45'ok_150 (coe v0))
                  (coe d_in1'45'ok_152 (coe v0))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10))
      C_Gp_60 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkRegs_156 (coe d_input1_144 (coe v0))
                  (coe d_output_146 (coe v0))
                  (coe du_gp'45'upd_160 (coe v2) (coe v3) (coe d_gp_148 (coe v0)))
                  (coe
                     du_gp'45'upd_160 (coe v2)
                     (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                     (coe d_gp'45'ok_150 (coe v0)))
                  (coe d_in1'45'ok_152 (coe v0)) (coe d_out'45'ok_154 (coe v0)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.reg-ok
d_reg'45'ok_202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_AbstractReg_54 -> Bool
d_reg'45'ok_202 ~v0 v1 v2 = du_reg'45'ok_202 v1 v2
du_reg'45'ok_202 :: T_Registers_128 -> T_AbstractReg_54 -> Bool
du_reg'45'ok_202 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe d_in1'45'ok_152 (coe v0)
      C_Output_58 -> coe d_out'45'ok_154 (coe v0)
      C_Gp_60 v2 -> coe d_gp'45'ok_150 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.clear-gp
d_clear'45'gp_214 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_Registers_128
d_clear'45'gp_214 ~v0 v1 = du_clear'45'gp_214 v1
du_clear'45'gp_214 :: T_Registers_128 -> T_Registers_128
du_clear'45'gp_214 v0
  = coe
      C_mkRegs_156 (coe d_input1_144 (coe v0))
      (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
      (coe (\ v1 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe d_in1'45'ok_152 (coe v0)) (coe d_out'45'ok_154 (coe v0))
-- Once.CCC.Machine.SMCore.bit-after
d_bit'45'after_226 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool -> Bool -> Bool
d_bit'45'after_226 ~v0 ~v1 ~v2 v3 v4 v5
  = du_bit'45'after_226 v3 v4 v5
du_bit'45'after_226 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 -> Bool -> Bool -> Bool
du_bit'45'after_226 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v3 -> coe v1
      MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ans-word
d_ans'45'word_236 :: MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Bool
d_ans'45'word_236 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_Int_32
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_Float_34
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.sclob-ok
d_sclob'45'ok_248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Bool) -> Integer -> Bool
d_sclob'45'ok_248 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe
         MAlonzo.Code.Data.Nat.Base.d__'8804''7495'__14
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'sclob_140 (coe v0))
         (coe v2))
      (coe v1 v2)
-- Once.CCC.Machine.SMCore.sclob-le
d_sclob'45'le_262 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sclob'45'le_262 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Bool) ->
  Integer ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_276 = erased
-- Once.CCC.Machine.SMCore.sigop-regs
d_sigop'45'regs_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Bool -> T_Registers_128 -> T_Registers_128
d_sigop'45'regs_286 v0 ~v1 v2 v3 v4 v5
  = du_sigop'45'regs_286 v0 v2 v3 v4 v5
du_sigop'45'regs_286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Bool -> T_Registers_128 -> T_Registers_128
du_sigop'45'regs_286 v0 v1 v2 v3 v4
  = coe
      C_mkRegs_156 (coe d_input1_144 (coe v4))
      (coe d_output_146 (coe v4)) (coe d_gp_148 (coe v4))
      (coe d_sclob'45'ok_248 (coe v0) (coe d_gp'45'ok_150 (coe v4)))
      (coe
         du_bit'45'after_226
         (coe
            MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
            (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v2)))
         (coe d_in1'45'ok_152 (coe v4))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8))
      (coe
         du_bit'45'after_226
         (coe
            MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
            (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v2)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8744'__30
            (coe d_ans'45'word_236 (coe v1)) (coe v3))
         (coe d_ans'45'word_236 (coe v1)))
-- Once.CCC.Machine.SMCore.sigop-regs-int
d_sigop'45'regs'45'int_310 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'regs'45'int_310 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_330 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  T_Registers_128 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_330 = erased
-- Once.CCC.Machine.SMCore.sigop-regs-read
d_sigop'45'regs'45'read_346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Bool ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'regs'45'read_346 = erased
-- Once.CCC.Machine.SMCore.mv-reg
d_mv'45'reg_370 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 -> T_AbstractReg_54 -> T_Registers_128
d_mv'45'reg_370 ~v0 v1 v2 v3 = du_mv'45'reg_370 v1 v2 v3
du_mv'45'reg_370 ::
  T_Registers_128 ->
  T_AbstractReg_54 -> T_AbstractReg_54 -> T_Registers_128
du_mv'45'reg_370 v0 v1 v2
  = let v3
          = coe
              du_writeReg_184 v0 v2 (coe du_readReg_172 (coe v0) (coe v1)) in
    coe
      (case coe v1 of
         C_Input1_56
           -> case coe v2 of
                C_Output_58
                  -> coe
                       C_mkRegs_156 (coe d_input1_144 (coe v0))
                       (coe d_input1_144 (coe v0)) (coe d_gp_148 (coe v0))
                       (coe d_gp'45'ok_150 (coe v0)) (coe d_in1'45'ok_152 (coe v0))
                       (coe d_in1'45'ok_152 (coe v0))
                _ -> coe v3
         C_Output_58
           -> case coe v2 of
                C_Input1_56
                  -> coe
                       C_mkRegs_156 (coe d_output_146 (coe v0))
                       (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
                       (coe d_gp'45'ok_150 (coe v0)) (coe d_out'45'ok_154 (coe v0))
                       (coe d_out'45'ok_154 (coe v0))
                _ -> coe v3
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.mv-reg-read
d_mv'45'reg'45'read_392 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mv'45'reg'45'read_392 = erased
-- Once.CCC.Machine.SMCore.drop-bit
d_drop'45'bit_440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> T_AbstractReg_54 -> T_Registers_128
d_drop'45'bit_440 ~v0 v1 v2 = du_drop'45'bit_440 v1 v2
du_drop'45'bit_440 ::
  T_Registers_128 -> T_AbstractReg_54 -> T_Registers_128
du_drop'45'bit_440 v0 v1
  = case coe v1 of
      C_Input1_56
        -> coe
             C_mkRegs_156 (coe d_input1_144 (coe v0))
             (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
             (coe d_gp'45'ok_150 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
             (coe d_out'45'ok_154 (coe v0))
      C_Output_58
        -> coe
             C_mkRegs_156 (coe d_input1_144 (coe v0))
             (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
             (coe d_gp'45'ok_150 (coe v0)) (coe d_in1'45'ok_152 (coe v0))
             (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
      C_Gp_60 v2
        -> coe
             C_mkRegs_156 (coe d_input1_144 (coe v0))
             (coe d_output_146 (coe v0)) (coe d_gp_148 (coe v0))
             (coe
                du_gp'45'upd_160 (coe v2)
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
                (coe d_gp'45'ok_150 (coe v0)))
             (coe d_in1'45'ok_152 (coe v0)) (coe d_out'45'ok_154 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.≡ᵇ-refl
d_'8801''7495''45'refl_452 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'refl_452 = erased
-- Once.CCC.Machine.SMCore.≡ᵇ-ne
d_'8801''7495''45'ne_460 ::
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'ne_460 = erased
-- Once.CCC.Machine.SMCore.gp-upd-same
d_gp'45'upd'45'same_488 ::
  () ->
  Integer ->
  AgdaAny ->
  (Integer -> AgdaAny) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'upd'45'same_488 = erased
-- Once.CCC.Machine.SMCore.gp-upd-other
d_gp'45'upd'45'other_508 ::
  () ->
  Integer ->
  Integer ->
  AgdaAny ->
  (Integer -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'upd'45'other_508 = erased
-- Once.CCC.Machine.SMCore.writeReg-ok
d_writeReg'45'ok_538 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  (T_AbstractReg_54 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'ok_538 = erased
-- Once.CCC.Machine.SMCore.writeReg-preserves
d_writeReg'45'preserves_654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'preserves_654 = erased
-- Once.CCC.Machine.SMCore.writeReg-same
d_writeReg'45'same_728 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'same_728 = erased
-- Once.CCC.Machine.SMCore.writeReg-read
d_writeReg'45'read_754 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_writeReg'45'read_754 ~v0 ~v1 v2 v3 ~v4
  = du_writeReg'45'read_754 v2 v3
du_writeReg'45'read_754 ::
  T_AbstractReg_54 ->
  T_AbstractReg_54 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_writeReg'45'read_754 v0 v1
  = coe du_by_768 (coe d__'8799'R__120 (coe v1) (coe v0))
-- Once.CCC.Machine.SMCore._.by
d_by_768 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_by_768 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_by_768 v5
du_by_768 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_by_768 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased)
             else coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ROpnd
d_ROpnd_772 = ()
data T_ROpnd_772
  = C_ro'45'reg_774 T_AbstractReg_54 |
    C_ro'45'at_776 T_AbstractReg_54 Integer
-- Once.CCC.Machine.SMCore.Cond
d_Cond_778 = ()
data T_Cond_778
  = C_cd'45'tag_780 T_AbstractReg_54 |
    C_cd'45'cmp_782 MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
                    T_AbstractReg_54 T_ROpnd_772
-- Once.CCC.Machine.SMCore.RegOp
d_RegOp_784 = ()
data T_RegOp_784
  = C_out'45'nz_786 |
    C_r'45'sigop_792 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                     MAlonzo.Code.Once.Spec.Type.T_Ty_8
                     MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 [T_ROpnd_772]
                     T_AbstractReg_54
-- Once.CCC.Machine.SMCore.RegOps
d_RegOps_794 = ()
data T_RegOps_794
  = C_constructor_820 (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool)
                      Bool Integer Integer
-- Once.CCC.Machine.SMCore.RegOps.inline
d_inline_812 ::
  T_RegOps_794 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline_812 v0
  = case coe v0 of
      C_constructor_820 v1 v2 v3 v4 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.mem-opnd
d_mem'45'opnd_814 :: T_RegOps_794 -> Bool
d_mem'45'opnd_814 v0
  = case coe v0 of
      C_constructor_820 v1 v2 v3 v4 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.align-1
d_align'45'1_816 :: T_RegOps_794 -> Integer
d_align'45'1_816 v0
  = case coe v0 of
      C_constructor_820 v1 v2 v3 v4 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.sig-clob
d_sig'45'clob_818 :: T_RegOps_794 -> Integer
d_sig'45'clob_818 v0
  = case coe v0 of
      C_constructor_820 v1 v2 v3 v4 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.sv-nz
d_sv'45'nz_824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_StoredValue_64
d_sv'45'nz_824 ~v0 v1 = du_sv'45'nz_824 v1
du_sv'45'nz_824 :: T_StoredValue_64 -> T_StoredValue_64
du_sv'45'nz_824 v0
  = case coe v0 of
      C_SV'45'Ptr_68 v1 -> coe C_SV'45'Tag_70 (coe (1 :: Integer))
      C_SV'45'Tag_70 v1
        -> coe
             C_SV'45'Tag_70
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v1) (coe (0 :: Integer))) (coe (0 :: Integer))
                (coe (1 :: Integer)))
      C_SV'45'Lit_74 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    C_SV'45'Tag_70
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v3) (coe (0 :: Integer))) (coe (0 :: Integer))
                       (coe (1 :: Integer)))
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe C_SV'45'Tag_70 (coe (1 :: Integer))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v1 -> coe C_SV'45'Tag_70 (coe (1 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.sv-word
d_sv'45'word_832 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Bool
d_sv'45'word_832 v0 v1
  = case coe v1 of
      C_SV'45'Ptr_68 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_SV'45'Tag_70 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_SV'45'Lit_74 v2 v3 v4
        -> case coe v3 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    ltInt (coe v4)
                    (coe
                       MAlonzo.Code.Data.Nat.Base.d__'94'__276 (coe (2 :: Integer))
                       (coe
                          MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14
                          (coe
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_218
                             (coe v0))))
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.nz-gate
d_nz'45'gate_840 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> Bool
d_nz'45'gate_840 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_out'45'ok_154 (coe v1))
      (coe d_sv'45'word_832 (coe v0) (coe d_output_146 (coe v1)))
-- Once.CCC.Machine.SMCore.nz-out
d_nz'45'out_848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'out_848 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_862 = erased
-- Once.CCC.Machine.SMCore.nz-sv
d_nz'45'sv_868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'sv_868 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_882 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_882 = erased
-- Once.CCC.Machine.SMCore.nz-both
d_nz'45'both_890 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'both_890 = erased
-- Once.CCC.Machine.SMCore.bit-word
d_bit'45'word_896 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bit'45'word_896 = erased
-- Once.CCC.Machine.SMCore._.pos
d_pos_906 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pos_906 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_916 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_916 = erased
-- Once.CCC.Machine.SMCore.LocState
d_LocState_920 a0 = ()
data T_LocState_920
  = C_mkLocState_956 T_Registers_128
                     (AgdaAny -> Integer -> Maybe T_StoredValue_64)
                     (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
                      Maybe T_StoredValue_64)
                     Bool [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58] Bool
                     Bool (Integer -> Bool)
-- Once.CCC.Machine.SMCore.LocState.regs
d_regs_940 :: T_LocState_920 -> T_Registers_128
d_regs_940 v0
  = case coe v0 of
      C_mkLocState_956 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.stackMem
d_stackMem_942 ::
  T_LocState_920 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_stackMem_942 v0
  = case coe v0 of
      C_mkLocState_956 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.heapMem
d_heapMem_944 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_heapMem_944 v0
  = case coe v0 of
      C_mkLocState_956 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.halted
d_halted_946 :: T_LocState_920 -> Bool
d_halted_946 v0
  = case coe v0 of
      C_mkLocState_956 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.ev-log
d_ev'45'log_948 ::
  T_LocState_920 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_ev'45'log_948 v0
  = case coe v0 of
      C_mkLocState_956 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.left
d_left_950 :: T_LocState_920 -> Bool
d_left_950 v0
  = case coe v0 of
      C_mkLocState_956 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.faulted
d_faulted_952 :: T_LocState_920 -> Bool
d_faulted_952 v0
  = case coe v0 of
      C_mkLocState_956 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.rdead
d_rdead_954 :: T_LocState_920 -> Integer -> Bool
d_rdead_954 v0
  = case coe v0 of
      C_mkLocState_956 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ending
d_ending_960 ::
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ending_960 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe d_left_950 (coe v0)) (coe d_faulted_952 (coe v0))
-- Once.CCC.Machine.SMCore.decodeWs
d_decodeWs_968 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  [T_StoredValue_64] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decodeWs_968 ~v0 v1 v2 v3 = du_decodeWs_968 v1 v2 v3
du_decodeWs_968 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  [T_StoredValue_64] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decodeWs_968 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                   (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8) (coe v2))
         MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
           -> case coe v2 of
                (:) v4 v5
                  -> case coe v4 of
                       C_SV'45'Lit_74 v6 v7 v8
                         -> case coe v7 of
                              MAlonzo.Code.Once.Type.C_fits'45'int_26
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                                        (coe v5))
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
           -> case coe v2 of
                (:) v4 v5
                  -> case coe v4 of
                       C_SV'45'Lit_74 v6 v7 v8
                         -> case coe v7 of
                              MAlonzo.Code.Once.Type.C_fits'45'float_28
                                -> coe
                                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                     (coe
                                        MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v8)
                                        (coe v5))
                              _ -> coe v3
                       _ -> coe v3
                _ -> coe v3
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v6 v7
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v8 v9
                  -> coe
                       du_decPair_976 (coe du_decodeWs_968 (coe v9) (coe v7))
                       (coe du_decodeWs_968 (coe v8) (coe v6) (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.decPair
d_decPair_976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  ([T_StoredValue_64] ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decPair_976 ~v0 ~v1 ~v2 v3 v4 = du_decPair_976 v3 v4
du_decPair_976 ::
  ([T_StoredValue_64] ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decPair_976 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe du_decPair2_984 (coe v3) (coe v0 v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.decPair2
d_decPair2_984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decPair2_984 ~v0 ~v1 ~v2 v3 v4 = du_decPair2_984 v3 v4
du_decPair2_984 ::
  AgdaAny ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decPair2_984 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v3))
                       (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.rSigopRes
d_rSigopRes_1024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
d_rSigopRes_1024 ~v0 v1 v2 v3 = du_rSigopRes_1024 v1 v2 v3
du_rSigopRes_1024 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
du_rSigopRes_1024 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe
             C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
             (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
      MAlonzo.Code.Once.Res.C_returns_12 v3
        -> coe C_SV'45'Lit_74 (coe v0) (coe v1) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.rSigopVal
d_rSigopVal_1038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_StoredValue_64
d_rSigopVal_1038 v0 v1 v2 v3 v4 v5 v6
  = let v7
          = coe
              C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
              (coe MAlonzo.Code.Once.Type.C_fits'45'int_26)
              (coe (0 :: Integer)) in
    coe
      (case coe v4 of
         MAlonzo.Code.Once.SigOp.Info.C_Pure_62
           -> case coe v5 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
                  -> case coe v6 of
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
                         -> case coe v9 of
                              MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v10 v11
                                -> coe
                                     du_rSigopRes_1024 (coe v2) (coe v8)
                                     (coe
                                        MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_214
                                           (coe v0))
                                        v3
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_218
                                           (coe v0))
                                        v10)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v7
                _ -> coe v7
         _ -> coe v7)
-- Once.CCC.Machine.SMCore.atWord
d_atWord_1058 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  Integer -> T_StoredValue_64 -> Maybe T_StoredValue_64
d_atWord_1058 ~v0 v1 v2 v3 = du_atWord_1058 v1 v2 v3
du_atWord_1058 ::
  T_LocState_920 ->
  Integer -> T_StoredValue_64 -> Maybe T_StoredValue_64
du_atWord_1058 v0 v1 v2
  = case coe v2 of
      C_SV'45'Ptr_68 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
               -> coe d_stackMem_942 v0 v4 (addInt (coe v1) (coe v5))
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
               -> coe
                    d_heapMem_944 v0
                    (MAlonzo.Code.Once.Memory.HeapAddress.d_offsetHL_90
                       (coe v4) (coe v1))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Tag_70 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Lit_74 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Code_76 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.regIn
d_regIn_1086 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> Bool
d_regIn_1086 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Output_58 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Gp_60 v2
        -> coe
             ltInt (coe v2)
             (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'gp_138 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.regRd
d_regRd_1098 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 -> T_AbstractReg_54 -> Bool
d_regRd_1098 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_regIn_1086 (coe v0) (coe v2))
      (coe du_reg'45'ok_202 (coe d_regs_940 (coe v1)) (coe v2))
-- Once.CCC.Machine.SMCore.ifRd
d_ifRd_1108 :: () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
d_ifRd_1108 ~v0 v1 v2 = du_ifRd_1108 v1 v2
du_ifRd_1108 :: Bool -> Maybe AgdaAny -> Maybe AgdaAny
du_ifRd_1108 v0 v1
  = if coe v0
      then coe v1
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.CCC.Machine.SMCore.opndWord
d_opndWord_1116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 -> T_ROpnd_772 -> Maybe T_StoredValue_64
d_opndWord_1116 v0 v1 v2
  = case coe v2 of
      C_ro'45'reg_774 v3
        -> coe
             du_ifRd_1108 (coe d_regRd_1098 (coe v0) (coe v1) (coe v3))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe du_readReg_172 (coe d_regs_940 (coe v1)) (coe v3)))
      C_ro'45'at_776 v3 v4
        -> coe
             du_ifRd_1108 (coe d_regRd_1098 (coe v0) (coe v1) (coe v3))
             (coe
                du_atWord_1058 (coe v1) (coe v4)
                (coe du_readReg_172 (coe d_regs_940 (coe v1)) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.intOf
d_intOf_1130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Maybe Integer
d_intOf_1130 ~v0 v1 = du_intOf_1130 v1
du_intOf_1130 :: T_StoredValue_64 -> Maybe Integer
du_intOf_1130 v0
  = case coe v0 of
      C_SV'45'Ptr_68 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Tag_70 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Lit_74 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3)
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.cmpTest
d_cmpTest_1136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64 -> Maybe Bool
d_cmpTest_1136 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
      (\ v4 ->
         coe
           MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44
           (\ v5 ->
              coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe
                   MAlonzo.Code.Data.Bool.Base.d_not_22
                   (coe
                      MAlonzo.Code.Once.Arith.CmpOp.d_cmp'45'word_22
                      (coe
                         MAlonzo.Code.Once.Spec.Numerics.d_int'45'bits_14
                         (coe
                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_218
                            (coe v0)))
                      (coe v1) (coe v4) (coe v5))))
           (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
           (coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (coe du_intOf_1130)
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v3))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (coe du_intOf_1130)
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v2)
-- Once.CCC.Machine.SMCore.consW
d_consW_1152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  Maybe [T_StoredValue_64] -> Maybe [T_StoredValue_64]
d_consW_1152 ~v0 v1 v2 = du_consW_1152 v1 v2
du_consW_1152 ::
  Maybe T_StoredValue_64 ->
  Maybe [T_StoredValue_64] -> Maybe [T_StoredValue_64]
du_consW_1152 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v2) (coe v3))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.opndWords
d_opndWords_1162 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 -> [T_ROpnd_772] -> Maybe [T_StoredValue_64]
d_opndWords_1162 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
      (:) v3 v4
        -> coe
             du_consW_1152 (coe d_opndWord_1116 (coe v0) (coe v1) (coe v3))
             (coe d_opndWords_1162 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.decodeM
d_decodeM_1176 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  Maybe [T_StoredValue_64] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decodeM_1176 ~v0 v1 v2 v3 = du_decodeM_1176 v1 v2 v3
du_decodeM_1176 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  Maybe [T_StoredValue_64] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decodeM_1176 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du_decodeWs_968 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.setReg
d_setReg_1186 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_RegOp_784 -> T_LocState_920 -> T_Registers_128
d_setReg_1186 v0 v1 v2
  = case coe v1 of
      C_out'45'nz_786
        -> coe
             du_writeReg_184 (d_regs_940 (coe v2)) (coe C_Output_58)
             (coe
                du_sv'45'nz_824
                (coe du_readReg_172 (coe d_regs_940 (coe v2)) (coe C_Output_58)))
      C_r'45'sigop_792 v3 v4 v5 v6 v7
        -> coe
             du_writeReg_184 (d_regs_940 (coe v2)) v7
             (d_rSigopVal_1038
                (coe v0) (coe v3) (coe v4) (coe v5)
                (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v5))
                (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v4))
                (coe
                   du_decodeM_1176 (coe v3)
                   (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v5))
                   (coe d_opndWords_1162 (coe v0) (coe v2) (coe v6))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.exec-reg-op
d_exec'45'reg'45'op_1202 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_RegOp_784 -> T_LocState_920 -> T_LocState_920
d_exec'45'reg'45'op_1202 v0 v1 v2
  = coe
      C_mkLocState_956 (coe d_setReg_1186 (coe v0) (coe v1) (coe v2))
      (coe d_stackMem_942 (coe v2)) (coe d_heapMem_944 (coe v2))
      (coe d_halted_946 (coe v2)) (coe d_ev'45'log_948 (coe v2))
      (coe d_left_950 (coe v2)) (coe d_faulted_952 (coe v2))
      (coe d_rdead_954 (coe v2))
-- Once.CCC.Machine.SMCore.AllocMode
d_AllocMode_1208 = ()
data T_AllocMode_1208 = C_Stack_1210 | C_Heap_1212
-- Once.CCC.Machine.SMCore.size-with-aux
d_size'45'with'45'aux_1220 ::
  Integer ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
d_size'45'with'45'aux_1220 v0 v1 ~v2 v3 v4
  = du_size'45'with'45'aux_1220 v0 v1 v3 v4
du_size'45'with'45'aux_1220 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
du_size'45'with'45'aux_1220 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then coe seq (coe v5) (coe v0)
             else coe seq (coe v5) (coe v2 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.size-with
d_size'45'with_1236 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
d_size'45'with_1236 v0 v1 v2 v3
  = coe
      du_size'45'with'45'aux_1220 (coe v0) (coe v3) (coe v2)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v1))
-- Once.CCC.Machine.SMCore.AllocState
d_AllocState_1248 a0 = ()
data T_AllocState_1248
  = C_mkAllocState_1388 AgdaAny
                        [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] Integer Integer Integer
                        (Integer -> Integer) (Integer -> Bool)
-- Once.CCC.Machine.SMCore.AllocState.current-frame
d_current'45'frame_1374 :: T_AllocState_1248 -> AgdaAny
d_current'45'frame_1374 v0
  = case coe v0 of
      C_mkAllocState_1388 v1 v2 v3 v4 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.saved-frames
d_saved'45'frames_1376 ::
  T_AllocState_1248 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_saved'45'frames_1376 v0
  = case coe v0 of
      C_mkAllocState_1388 v1 v2 v3 v4 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.frame-slots
d_frame'45'slots_1378 :: T_AllocState_1248 -> Integer
d_frame'45'slots_1378 v0
  = case coe v0 of
      C_mkAllocState_1388 v1 v2 v3 v4 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.next-slot
d_next'45'slot_1380 :: T_AllocState_1248 -> Integer
d_next'45'slot_1380 v0
  = case coe v0 of
      C_mkAllocState_1388 v1 v2 v3 v4 v5 v6 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.next-heap-ref
d_next'45'heap'45'ref_1382 :: T_AllocState_1248 -> Integer
d_next'45'heap'45'ref_1382 v0
  = case coe v0 of
      C_mkAllocState_1388 v1 v2 v3 v4 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.block-size
d_block'45'size_1384 :: T_AllocState_1248 -> Integer -> Integer
d_block'45'size_1384 v0
  = case coe v0 of
      C_mkAllocState_1388 v1 v2 v3 v4 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.freed
d_freed_1386 :: T_AllocState_1248 -> Integer -> Bool
d_freed_1386 v0
  = case coe v0 of
      C_mkAllocState_1388 v1 v2 v3 v4 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.readStackLoc
d_readStackLoc_1448 ::
  T_LocState_920 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_1448 v0 v1 v2 = coe d_stackMem_942 v0 v1 v2
-- Once.CCC.Machine.SMCore.MemOps.readHeapLoc
d_readHeapLoc_1456 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_1456 v0 v1 = coe d_heapMem_944 v0 v1
-- Once.CCC.Machine.SMCore.MemOps.readLoc
d_readLoc_1462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_1462 ~v0 v1 v2 = du_readLoc_1462 v1 v2
du_readLoc_1462 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_1462 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe d_stackMem_942 v0 v2 v3
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe d_heapMem_944 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeStackMem-aux
d_writeStackMem'45'aux_1482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_1482 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_writeStackMem'45'aux_1482 v5 v6 v7 v8
du_writeStackMem'45'aux_1482 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_1482 v0 v1 v2 v3
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then coe
                    seq (coe v5)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v6 v7
                         -> if coe v6
                              then coe
                                     seq (coe v7)
                                     (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v3))
                              else coe seq (coe v7) (coe v2)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             else coe seq (coe v5) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeStackMem
d_writeStackMem_1490 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_1490 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_writeStackMem'45'aux_1482
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__112 v0 v2 v5)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v6))
      (coe v1 v5 v6) (coe v4)
-- Once.CCC.Machine.SMCore.MemOps.clear-frame-aux
d_clear'45'frame'45'aux_1512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_1512 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_clear'45'frame'45'aux_1512 v5 v6 v7
du_clear'45'frame'45'aux_1512 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_1512 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (case coe v1 of
                       MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v5 v6
                         -> if coe v5
                              then coe
                                     seq (coe v6) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
                              else coe seq (coe v6) (coe v2)
                       _ -> MAlonzo.RTE.mazUnreachableError)
             else coe seq (coe v4) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.clear-frame
d_clear'45'frame_1518 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_1518 v0 v1 v2 v3 v4 v5
  = coe
      du_clear'45'frame'45'aux_1512
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__112 v0 v2 v4)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'60''63'__3172 (coe v5)
         (coe v3))
      (coe v1 v4 v5)
-- Once.CCC.Machine.SMCore.MemOps.clear-frame-just
d_clear'45'frame'45'just_1542 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_1542 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeHeapMem-aux
d_writeHeapMem'45'aux_1594 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_1594 ~v0 ~v1 ~v2 v3 v4 v5
  = du_writeHeapMem'45'aux_1594 v3 v4 v5
du_writeHeapMem'45'aux_1594 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_1594 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             else coe seq (coe v4) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeHeapMem
d_writeHeapMem_1600 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_1600 ~v0 v1 v2 v3 v4
  = du_writeHeapMem_1600 v1 v2 v3 v4
du_writeHeapMem_1600 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_1600 v0 v1 v2 v3
  = coe
      du_writeHeapMem'45'aux_1594
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d__'8799'HL__72 (coe v1)
         (coe v3))
      (coe v0 v3) (coe v2)
-- Once.CCC.Machine.SMCore.MemOps.forgetHeapMem-aux
d_forgetHeapMem'45'aux_1614 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_1614 ~v0 ~v1 ~v2 v3 v4
  = du_forgetHeapMem'45'aux_1614 v3 v4
du_forgetHeapMem'45'aux_1614 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_1614 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             else coe seq (coe v3) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.forgetHeapMem
d_forgetHeapMem_1618 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_1618 ~v0 v1 v2 v3 = du_forgetHeapMem_1618 v1 v2 v3
du_forgetHeapMem_1618 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_1618 v0 v1 v2
  = coe
      du_forgetHeapMem'45'aux_1614
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d__'8799'HL__72 (coe v1)
         (coe v2))
      (coe v0 v2)
-- Once.CCC.Machine.SMCore.MemOps.clearBlock-aux
d_clearBlock'45'aux_1630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_1630 ~v0 ~v1 ~v2 v3 v4
  = du_clearBlock'45'aux_1630 v3 v4
du_clearBlock'45'aux_1630 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_1630 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             else coe seq (coe v3) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.clearBlock
d_clearBlock_1634 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_1634 ~v0 v1 v2 v3 = du_clearBlock_1634 v1 v2 v3
du_clearBlock_1634 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_1634 v0 v1 v2
  = coe
      du_clearBlock'45'aux_1630
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
         (coe
            MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
            (coe
               MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v2)))
         (coe v1))
      (coe v0 v2)
-- Once.CCC.Machine.SMCore.MemOps.writeLocToStack
d_writeLocToStack_1642 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_920
d_writeLocToStack_1642 v0 v1 v2 v3 v4
  = coe
      C_mkLocState_956 (coe d_regs_940 (coe v1))
      (coe
         d_writeStackMem_1490 (coe v0) (coe d_stackMem_942 (coe v1))
         (coe v2) (coe v3) (coe v4))
      (coe d_heapMem_944 (coe v1)) (coe d_halted_946 (coe v1))
      (coe d_ev'45'log_948 (coe v1)) (coe d_left_950 (coe v1))
      (coe d_faulted_952 (coe v1)) (coe d_rdead_954 (coe v1))
-- Once.CCC.Machine.SMCore.MemOps.writeLocToHeap
d_writeLocToHeap_1652 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_920
d_writeLocToHeap_1652 ~v0 v1 v2 v3
  = du_writeLocToHeap_1652 v1 v2 v3
du_writeLocToHeap_1652 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_920
du_writeLocToHeap_1652 v0 v1 v2
  = coe
      C_mkLocState_956 (coe d_regs_940 (coe v0))
      (coe d_stackMem_942 (coe v0))
      (coe
         du_writeHeapMem_1600 (coe d_heapMem_944 (coe v0)) (coe v1)
         (coe v2))
      (coe d_halted_946 (coe v0)) (coe d_ev'45'log_948 (coe v0))
      (coe d_left_950 (coe v0)) (coe d_faulted_952 (coe v0))
      (coe d_rdead_954 (coe v0))
-- Once.CCC.Machine.SMCore.MemOps.writeLoc
d_writeLoc_1660 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920
d_writeLoc_1660 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
        -> coe
             d_writeLocToStack_1642 (coe v0) (coe v1) (coe v4) (coe v5) (coe v3)
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
        -> case coe v3 of
             C_SV'45'Ptr_68 v5
               -> coe
                    seq (coe v5)
                    (coe du_writeLocToHeap_1652 (coe v1) (coe v4) (coe v3))
             C_SV'45'Tag_70 v5
               -> coe du_writeLocToHeap_1652 (coe v1) (coe v4) (coe v3)
             C_SV'45'Lit_74 v5 v6 v7
               -> coe du_writeLocToHeap_1652 (coe v1) (coe v4) (coe v3)
             C_SV'45'Code_76 v5
               -> coe du_writeLocToHeap_1652 (coe v1) (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-regs
d_writeLoc'45'regs_1710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_1710 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-halted
d_writeLoc'45'halted_1748 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_1748 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_1788 ::
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_1788 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_1808 ::
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_1808 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_1836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_920 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_1836 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_1868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_1868 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2146 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2146 = erased
-- Once.CCC.Machine.SMCore.LocSourceExt
d_LocSourceExt_2198 a0 = ()
data T_LocSourceExt_2198
  = C_Loc_2202 MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 |
    C_IndReg_2204 T_AbstractReg_54 | C_IndRegSuc_2206 T_AbstractReg_54
-- Once.CCC.Machine.SMCore.sv-as-loc
d_sv'45'as'45'loc_2210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_sv'45'as'45'loc_2210 ~v0 v1 = du_sv'45'as'45'loc_2210 v1
du_sv'45'as'45'loc_2210 ::
  T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_sv'45'as'45'loc_2210 v0
  = case coe v0 of
      C_SV'45'Ptr_68 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      C_SV'45'Tag_70 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Lit_74 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_SV'45'Code_76 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.resolveSourceExt
d_resolveSourceExt_2216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_LocSourceExt_2198 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_resolveSourceExt_2216 ~v0 v1 v2 = du_resolveSourceExt_2216 v1 v2
du_resolveSourceExt_2216 ::
  T_Registers_128 ->
  T_LocSourceExt_2198 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_resolveSourceExt_2216 v0 v1
  = case coe v1 of
      C_Loc_2202 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
      C_IndReg_2204 v2
        -> coe
             du_sv'45'as'45'loc_2210 (coe du_readReg_172 (coe v0) (coe v2))
      C_IndRegSuc_2206 v2
        -> let v3
                 = coe
                     du_sv'45'as'45'loc_2210 (coe du_readReg_172 (coe v0) (coe v2)) in
           coe
             (case coe v3 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe du_sucLoc_80 (coe v4))
                MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
                _ -> MAlonzo.RTE.mazUnreachableError)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Instr
d_Instr_2246 a0 = ()
data T_Instr_2246
  = C_load_2250 T_AbstractReg_54 T_LocSourceExt_2198 |
    C_store_2252 T_LocSourceExt_2198 T_AbstractReg_54 |
    C_mov_2254 T_AbstractReg_54 T_AbstractReg_54
-- Once.CCC.Machine.SMCore.win-pick
d_win'45'pick_2258 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool -> Bool
d_win'45'pick_2258 ~v0 v1 v2 v3 = du_win'45'pick_2258 v1 v2 v3
du_win'45'pick_2258 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool -> Bool
du_win'45'pick_2258 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe MAlonzo.Code.Data.Bool.Base.d__'8744'__30 (coe v1) (coe v2))
             else coe seq (coe v4) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame
d_clear'45'frame_2274 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_2274 v0 = coe d_clear'45'frame_1518 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame-aux
d_clear'45'frame'45'aux_2276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_2276 ~v0 = du_clear'45'frame'45'aux_2276
du_clear'45'frame'45'aux_2276 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_2276 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1512 v4 v5 v6
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame-just
d_clear'45'frame'45'just_2278 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_2278 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.clearBlock
d_clearBlock_2280 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_2280 ~v0 = du_clearBlock_2280
du_clearBlock_2280 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_2280 = coe du_clearBlock_1634
-- Once.CCC.Machine.SMCore.ExecFinal._.clearBlock-aux
d_clearBlock'45'aux_2282 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_2282 ~v0 = du_clearBlock'45'aux_2282
du_clearBlock'45'aux_2282 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_2282 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1630 v2 v3
-- Once.CCC.Machine.SMCore.ExecFinal._.forgetHeapMem
d_forgetHeapMem_2284 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_2284 ~v0 = du_forgetHeapMem_2284
du_forgetHeapMem_2284 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_2284 = coe du_forgetHeapMem_1618
-- Once.CCC.Machine.SMCore.ExecFinal._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_2286 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_2286 ~v0 = du_forgetHeapMem'45'aux_2286
du_forgetHeapMem'45'aux_2286 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_2286 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1614 v2 v3
-- Once.CCC.Machine.SMCore.ExecFinal._.readHeapLoc
d_readHeapLoc_2288 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_2288 v0 v1 = coe d_heapMem_944 v0 v1
-- Once.CCC.Machine.SMCore.ExecFinal._.readLoc
d_readLoc_2290 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_2290 ~v0 = du_readLoc_2290
du_readLoc_2290 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_2290 = coe du_readLoc_1462
-- Once.CCC.Machine.SMCore.ExecFinal._.readStackLoc
d_readStackLoc_2292 ::
  T_LocState_920 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_2292 v0 v1 v2 = coe d_stackMem_942 v0 v1 v2
-- Once.CCC.Machine.SMCore.ExecFinal._.writeHeapMem
d_writeHeapMem_2294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_2294 ~v0 = du_writeHeapMem_2294
du_writeHeapMem_2294 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_2294 = coe du_writeHeapMem_1600
-- Once.CCC.Machine.SMCore.ExecFinal._.writeHeapMem-aux
d_writeHeapMem'45'aux_2296 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_2296 ~v0 = du_writeHeapMem'45'aux_2296
du_writeHeapMem'45'aux_2296 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_2296 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1594 v2 v3 v4
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc
d_writeLoc_2298 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920
d_writeLoc_2298 v0 = coe d_writeLoc_1660 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-halted
d_writeLoc'45'halted_2300 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_2300 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_2302 ::
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_2302 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2304 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2304 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_920 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2306 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2308 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2308 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-regs
d_writeLoc'45'regs_2310 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_2310 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_2312 ::
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_2312 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLocToHeap
d_writeLocToHeap_2314 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_920
d_writeLocToHeap_2314 ~v0 = du_writeLocToHeap_2314
du_writeLocToHeap_2314 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_920
du_writeLocToHeap_2314 = coe du_writeLocToHeap_1652
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLocToStack
d_writeLocToStack_2316 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_920
d_writeLocToStack_2316 v0 = coe d_writeLocToStack_1642 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeStackMem
d_writeStackMem_2318 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_2318 v0 = coe d_writeStackMem_1490 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeStackMem-aux
d_writeStackMem'45'aux_2320 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_2320 ~v0 = du_writeStackMem'45'aux_2320
du_writeStackMem'45'aux_2320 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_2320 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1482 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-with-value
d_exec'45'load'45'with'45'value_2322 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'load'45'with'45'value_2322 ~v0 v1 v2
  = du_exec'45'load'45'with'45'value_2322 v1 v2
du_exec'45'load'45'with'45'value_2322 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
du_exec'45'load'45'with'45'value_2322 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_956 (coe du_writeReg_184 (d_regs_940 (coe v3)) v0 v2)
                  (coe d_stackMem_942 (coe v3)) (coe d_heapMem_944 (coe v3))
                  (coe d_halted_946 (coe v3)) (coe d_ev'45'log_948 (coe v3))
                  (coe d_left_950 (coe v3)) (coe d_faulted_952 (coe v3))
                  (coe d_rdead_954 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v2))
                  (coe d_stackMem_942 (coe v2)) (coe d_heapMem_944 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v2)) (coe d_left_950 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_2334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'load'45'via'45'resolved_2334 ~v0 v1 v2
  = du_exec'45'load'45'via'45'resolved_2334 v1 v2
du_exec'45'load'45'via'45'resolved_2334 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'load'45'via'45'resolved_2334 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  du_exec'45'load'45'with'45'value_2322 v0
                  (coe du_readLoc_1462 (coe v3) (coe v2)) v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v2))
                  (coe d_stackMem_942 (coe v2)) (coe d_heapMem_944 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v2)) (coe d_left_950 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-load-value
d_rec'45'load'45'value_2346 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> Bool -> T_LocState_920 -> T_LocState_920
d_rec'45'load'45'value_2346 ~v0 v1 v2
  = du_rec'45'load'45'value_2346 v1 v2
du_rec'45'load'45'value_2346 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> Bool -> T_LocState_920 -> T_LocState_920
du_rec'45'load'45'value_2346 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 ->
                coe
                  C_mkLocState_956 (coe du_writeReg_184 (d_regs_940 (coe v4)) v0 v2)
                  (coe d_stackMem_942 (coe v4)) (coe d_heapMem_944 (coe v4))
                  (coe d_halted_946 (coe v4)) (coe d_ev'45'log_948 (coe v4))
                  (coe d_left_950 (coe v4)) (coe d_faulted_952 (coe v4))
                  (coe d_rdead_954 (coe v4)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                if coe v2
                  then coe
                         (\ v3 ->
                            coe
                              C_mkLocState_956
                              (coe du_drop'45'bit_440 (coe d_regs_940 (coe v3)) (coe v0))
                              (coe d_stackMem_942 (coe v3)) (coe d_heapMem_944 (coe v3))
                              (coe d_halted_946 (coe v3)) (coe d_ev'45'log_948 (coe v3))
                              (coe d_left_950 (coe v3)) (coe d_faulted_952 (coe v3))
                              (coe d_rdead_954 (coe v3)))
                  else coe
                         (\ v3 ->
                            coe
                              C_mkLocState_956 (coe d_regs_940 (coe v3))
                              (coe d_stackMem_942 (coe v3)) (coe d_heapMem_944 (coe v3))
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                              (coe d_ev'45'log_948 (coe v3)) (coe d_left_950 (coe v3))
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                              (coe d_rdead_954 (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-load
d_rec'45'load_2364 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_rec'45'load_2364 ~v0 v1 v2 v3 = du_rec'45'load_2364 v1 v2 v3
du_rec'45'load_2364 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_rec'45'load_2364 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             (\ v4 ->
                coe
                  du_rec'45'load'45'value_2346 v0
                  (coe du_readLoc_1462 (coe v4) (coe v3)) (coe d_rdead_954 v4 v1) v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v3))
                  (coe d_stackMem_942 (coe v3)) (coe d_heapMem_944 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v3)) (coe d_left_950 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-forget
d_rec'45'forget_2380 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_rec'45'forget_2380 ~v0 v1 v2 = du_rec'45'forget_2380 v1 v2
du_rec'45'forget_2380 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_rec'45'forget_2380 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v3 v4
               -> coe
                    (\ v5 ->
                       coe
                         C_mkLocState_956 (coe d_regs_940 (coe v5))
                         (coe d_stackMem_942 (coe v5)) (coe d_heapMem_944 (coe v5))
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                         (coe d_ev'45'log_948 (coe v5)) (coe d_left_950 (coe v5))
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                         (coe d_rdead_954 (coe v5)))
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v3
               -> coe
                    (\ v4 ->
                       coe
                         C_mkLocState_956 (coe d_regs_940 (coe v4))
                         (coe d_stackMem_942 (coe v4))
                         (coe du_forgetHeapMem_1618 (coe d_heapMem_944 (coe v4)) (coe v3))
                         (coe d_halted_946 (coe v4)) (coe d_ev'45'log_948 (coe v4))
                         (coe d_left_950 (coe v4)) (coe d_faulted_952 (coe v4))
                         (coe
                            du_gp'45'upd_160 (coe v0)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                            (coe d_rdead_954 (coe v4))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v2))
                  (coe d_stackMem_942 (coe v2)) (coe d_heapMem_944 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v2)) (coe d_left_950 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_2396 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'via'45'resolved_2396 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 -> d_writeLoc_1660 (coe v0) (coe v4) (coe v2) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v3))
                  (coe d_stackMem_942 (coe v3)) (coe d_heapMem_944 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v3)) (coe d_left_950 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-store
d_rec'45'store_2406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_rec'45'store_2406 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v3)
      (coe d_exec'45'store'45'via'45'resolved_2396 v0 v2 v4 v5)
      (coe du_rec'45'forget_2380 v1 v2 v5)
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_2418 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'load'45'at'45'resolved_2418 ~v0 v1 v2 v3
  = du_exec'45'load'45'at'45'resolved_2418 v1 v2 v3
du_exec'45'load'45'at'45'resolved_2418 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'load'45'at'45'resolved_2418 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             (\ v4 ->
                coe
                  du_exec'45'load'45'with'45'value_2322 v1
                  (coe
                     du_readLoc_1462 (coe v4) (coe du_offsetLoc_90 (coe v3) (coe v0)))
                  v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v3))
                  (coe d_stackMem_942 (coe v3)) (coe d_heapMem_944 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v3)) (coe d_left_950 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.in-block?
d_in'45'block'63'_2434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_2434 ~v0 v1 v2 = du_in'45'block'63'_2434 v1 v2
du_in'45'block'63'_2434 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_2434 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe
             ltInt
             (coe
                MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'offset_46 (coe v2))
             (coe
                v0
                (MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                   (coe
                      MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-in-block
d_exec'45'store'45'in'45'block_2442 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'in'45'block_2442 v0 v1
  = if coe v1
      then coe
             (\ v2 v3 v4 -> d_writeLoc_1660 (coe v0) (coe v4) (coe v2) (coe v3))
      else coe
             (\ v2 v3 v4 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v4))
                  (coe d_stackMem_942 (coe v4)) (coe d_heapMem_944 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v4)) (coe d_left_950 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v4)))
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_2452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'at'45'resolved_2452 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             (\ v5 v6 ->
                coe
                  d_exec'45'store'45'in'45'block_2442 v0
                  (coe
                     du_in'45'block'63'_2434 (coe v1)
                     (coe du_offsetLoc_90 (coe v4) (coe v2)))
                  (coe du_offsetLoc_90 (coe v4) (coe v2)) v5 v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v4 v5 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v5))
                  (coe d_stackMem_942 (coe v5)) (coe d_heapMem_944 (coe v5))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v5)) (coe d_left_950 (coe v5))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-addr-in-block
d_exec'45'addr'45'in'45'block_2470 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'addr'45'in'45'block_2470 ~v0 v1 v2
  = du_exec'45'addr'45'in'45'block_2470 v1 v2
du_exec'45'addr'45'in'45'block_2470 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'addr'45'in'45'block_2470 v0 v1
  = if coe v1
      then coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_956
                  (coe
                     du_writeReg_184 (d_regs_940 (coe v3)) v0
                     (coe C_SV'45'Ptr_68 (coe v2)))
                  (coe d_stackMem_942 (coe v3)) (coe d_heapMem_944 (coe v3))
                  (coe d_halted_946 (coe v3)) (coe d_ev'45'log_948 (coe v3))
                  (coe d_left_950 (coe v3)) (coe d_faulted_952 (coe v3))
                  (coe d_rdead_954 (coe v3)))
      else coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v3))
                  (coe d_stackMem_942 (coe v3)) (coe d_heapMem_944 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v3)) (coe d_left_950 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v3)))
-- Once.CCC.Machine.SMCore.ExecFinal.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_2482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'addr'45'at'45'resolved_2482 ~v0 v1 v2 v3 v4
  = du_exec'45'addr'45'at'45'resolved_2482 v1 v2 v3 v4
du_exec'45'addr'45'at'45'resolved_2482 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'addr'45'at'45'resolved_2482 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             (\ v5 ->
                coe
                  du_exec'45'addr'45'in'45'block_2470 v0
                  (coe
                     du_in'45'block'63'_2434 (coe v1)
                     (coe du_offsetLoc_90 (coe v4) (coe v2)))
                  (coe du_offsetLoc_90 (coe v4) (coe v2)) v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v4 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v4))
                  (coe d_stackMem_942 (coe v4)) (coe d_heapMem_944 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v4)) (coe d_left_950 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.live-frames
d_live'45'frames_2502 ::
  T_AllocState_1248 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_2502 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1374 (coe v0))
         (coe d_frame'45'slots_1378 (coe v0)))
      (coe d_saved'45'frames_1376 (coe v0))
-- Once.CCC.Machine.SMCore.ExecFinal.in-window
d_in'45'window_2506 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_2506 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    du_win'45'pick_2258
                    (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__112 v0 v6 v2)
                    (coe ltInt (coe v3) (coe v7))
                    (coe d_in'45'window_2506 (coe v0) (coe v5) (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate
d_stack'45'gate_2522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_2522 ~v0 v1 v2 = du_stack'45'gate_2522 v1 v2
du_stack'45'gate_2522 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_2522 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.CCC.Machine.SMCore.ExecFinal.live-size
d_live'45'size_2526 :: T_AllocState_1248 -> Integer -> Integer
d_live'45'size_2526 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1386 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1384 v0 v1)
-- Once.CCC.Machine.SMCore.ExecFinal.rec-at
d_rec'45'at_2532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_2532 ~v0 v1 v2 = du_rec'45'at_2532 v1 v2
du_rec'45'at_2532 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_2532 v0 v1
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      _ -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                (coe
                   MAlonzo.Code.Once.Memory.HeapAddress.C_heap'45'loc_48
                   (coe
                      MAlonzo.Code.Once.Memory.HeapAddress.C_mkHeapRef_14
                      (coe (0 :: Integer)))
                   (coe v1)))
-- Once.CCC.Machine.SMCore.ExecFinal.rec-gate
d_rec'45'gate_2536 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_2536 ~v0 v1 v2 = du_rec'45'gate_2536 v1 v2
du_rec'45'gate_2536 ::
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_2536 v0 v1
  = coe
      du_rec'45'at_2532 (coe d_next'45'heap'45'ref_1382 (coe v0))
      (coe v1)
-- Once.CCC.Machine.SMCore.ExecFinal.frame-gate
d_frame'45'gate_2542 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_2542 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe
                    du_stack'45'gate_2522
                    (coe
                       d_in'45'window_2506 (coe v0)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe d_current'45'frame_1374 (coe v1))
                             (coe d_frame'45'slots_1378 (coe v1)))
                          (coe d_saved'45'frames_1376 (coe v1)))
                       (coe v5) (coe addInt (coe v2) (coe v6)))
                    (coe v4)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5 -> coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.heap-gate
d_heap'45'gate_2562 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_2562 ~v0 v1 = du_heap'45'gate_2562 v1
du_heap'45'gate_2562 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_2562 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2 -> coe v0
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate-or
d_stack'45'gate'45'or_2570 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_2570 ~v0 v1 ~v2
  = du_stack'45'gate'45'or_2570 v1
du_stack'45'gate'45'or_2570 ::
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_2570 v0
  = if coe v0
      then coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate-true
d_stack'45'gate'45'true_2580 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_2580 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.gate-or
d_gate'45'or_2592 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_2592 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
        -> coe
             du_stack'45'gate'45'or_2570
             (coe
                d_in'45'window_2506 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe d_current'45'frame_1374 (coe v1))
                      (coe d_frame'45'slots_1378 (coe v1)))
                   (coe d_saved'45'frames_1376 (coe v1)))
                (coe v4) (coe addInt (coe v2) (coe v5)))
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.range-ok
d_range'45'ok_2608 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_2608 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                C_SV'45'Ptr_68 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
                         -> coe
                              d_in'45'window_2506 (coe v0) (coe v1) (coe v6)
                              (coe addInt (coe v4) (coe v7))
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> MAlonzo.RTE.mazUnreachableError
                C_SV'45'Tag_70 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                C_SV'45'Lit_74 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                C_SV'45'Code_76 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecFinal.ans-ok
d_ans'45'ok_2636 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_2636 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                C_SV'45'Ptr_68 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
                         -> coe
                              d_in'45'window_2506 (coe v0) (coe v1) (coe v6)
                              (coe addInt (coe v4) (coe v7))
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                       _ -> MAlonzo.RTE.mazUnreachableError
                C_SV'45'Tag_70 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                C_SV'45'Lit_74 v5 v6 v7
                  -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                C_SV'45'Code_76 v5 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecFinal.same-frame
d_same'45'frame_2666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_2666 ~v0 ~v1 v2 v3 = du_same'45'frame_2666 v2 v3
du_same'45'frame_2666 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_2666 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe seq (coe v3) (coe v1)
             else coe seq (coe v3) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.after-arg
d_after'45'arg_2670 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_2670 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (let v5 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
              coe
                (case coe v2 of
                   C_SV'45'Ptr_68 v6
                     -> case coe v6 of
                          MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v7 v8
                            -> case coe v3 of
                                 C_SV'45'Ptr_68 v9
                                   -> case coe v9 of
                                        MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v10 v11
                                          -> coe
                                               du_same'45'frame_2666
                                               (coe
                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__112
                                                  v0 v7 v10)
                                               (coe ltInt (coe addInt (coe v4) (coe v8)) (coe v11))
                                        _ -> coe v5
                                 _ -> coe v5
                          _ -> coe v5
                   _ -> coe v5))
-- Once.CCC.Machine.SMCore.ExecFinal.exec
d_exec_2684 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2246 -> T_LocState_920 -> T_LocState_920
d_exec_2684 v0 v1
  = case coe v1 of
      C_load_2250 v2 v3
        -> coe
             (\ v4 ->
                coe
                  du_exec'45'load'45'via'45'resolved_2334 v2
                  (coe du_resolveSourceExt_2216 (coe d_regs_940 (coe v4)) (coe v3))
                  v4)
      C_store_2252 v2 v3
        -> coe
             (\ v4 ->
                coe
                  d_exec'45'store'45'via'45'resolved_2396 v0
                  (coe du_resolveSourceExt_2216 (coe d_regs_940 (coe v4)) (coe v2))
                  (coe du_readReg_172 (coe d_regs_940 (coe v4)) (coe v3)) v4)
      C_mov_2254 v2 v3
        -> coe
             (\ v4 ->
                coe
                  C_mkLocState_956
                  (coe
                     du_writeReg_184 (d_regs_940 (coe v4)) v2
                     (coe du_readReg_172 (coe d_regs_940 (coe v4)) (coe v3)))
                  (coe d_stackMem_942 (coe v4)) (coe d_heapMem_944 (coe v4))
                  (coe d_halted_946 (coe v4)) (coe d_ev'45'log_948 (coe v4))
                  (coe d_left_950 (coe v4)) (coe d_faulted_952 (coe v4))
                  (coe d_rdead_954 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-just
d_exec'45'load'45'just_2710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_2710 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-nothing
d_exec'45'load'45'nothing_2716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_2716 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.execList
d_execList_2718 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2246] -> T_LocState_920 -> T_LocState_920
d_execList_2718 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> let v5 = d_halted_946 (coe v2) in
           coe
             (if coe v5
                then coe v2
                else coe
                       d_execList_2718 (coe v0) (coe v4) (coe d_exec_2684 v0 v3 v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame
d_clear'45'frame_2750 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_2750 v0 = coe d_clear'45'frame_1518 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame-aux
d_clear'45'frame'45'aux_2752 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_2752 ~v0 = du_clear'45'frame'45'aux_2752
du_clear'45'frame'45'aux_2752 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_2752 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1512 v4 v5 v6
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame-just
d_clear'45'frame'45'just_2754 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_2754 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.clearBlock
d_clearBlock_2756 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_2756 ~v0 = du_clearBlock_2756
du_clearBlock_2756 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_2756 = coe du_clearBlock_1634
-- Once.CCC.Machine.SMCore.ExecLemmas._.clearBlock-aux
d_clearBlock'45'aux_2758 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_2758 ~v0 = du_clearBlock'45'aux_2758
du_clearBlock'45'aux_2758 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_2758 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1630 v2 v3
-- Once.CCC.Machine.SMCore.ExecLemmas._.forgetHeapMem
d_forgetHeapMem_2760 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_2760 ~v0 = du_forgetHeapMem_2760
du_forgetHeapMem_2760 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_2760 = coe du_forgetHeapMem_1618
-- Once.CCC.Machine.SMCore.ExecLemmas._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_2762 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_2762 ~v0 = du_forgetHeapMem'45'aux_2762
du_forgetHeapMem'45'aux_2762 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_2762 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1614 v2 v3
-- Once.CCC.Machine.SMCore.ExecLemmas._.readHeapLoc
d_readHeapLoc_2764 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_2764 v0 v1 = coe d_heapMem_944 v0 v1
-- Once.CCC.Machine.SMCore.ExecLemmas._.readLoc
d_readLoc_2766 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_2766 ~v0 = du_readLoc_2766
du_readLoc_2766 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_2766 = coe du_readLoc_1462
-- Once.CCC.Machine.SMCore.ExecLemmas._.readStackLoc
d_readStackLoc_2768 ::
  T_LocState_920 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_2768 v0 v1 v2 = coe d_stackMem_942 v0 v1 v2
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeHeapMem
d_writeHeapMem_2770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_2770 ~v0 = du_writeHeapMem_2770
du_writeHeapMem_2770 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_2770 = coe du_writeHeapMem_1600
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeHeapMem-aux
d_writeHeapMem'45'aux_2772 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_2772 ~v0 = du_writeHeapMem'45'aux_2772
du_writeHeapMem'45'aux_2772 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_2772 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1594 v2 v3 v4
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc
d_writeLoc_2774 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920
d_writeLoc_2774 v0 = coe d_writeLoc_1660 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-halted
d_writeLoc'45'halted_2776 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_2776 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_2778 ::
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_2778 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2780 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2782 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_920 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2782 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2784 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2784 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-regs
d_writeLoc'45'regs_2786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_2786 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_2788 ::
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_2788 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLocToHeap
d_writeLocToHeap_2790 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_920
d_writeLocToHeap_2790 ~v0 = du_writeLocToHeap_2790
du_writeLocToHeap_2790 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_920
du_writeLocToHeap_2790 = coe du_writeLocToHeap_1652
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLocToStack
d_writeLocToStack_2792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_920
d_writeLocToStack_2792 v0 = coe d_writeLocToStack_1642 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeStackMem
d_writeStackMem_2794 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_2794 v0 = coe d_writeStackMem_1490 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeStackMem-aux
d_writeStackMem'45'aux_2796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_2796 ~v0 = du_writeStackMem'45'aux_2796
du_writeStackMem'45'aux_2796 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_2796 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1482 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.ExecLemmas._.after-arg
d_after'45'arg_2800 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_2800 v0 = coe d_after'45'arg_2670 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.ans-ok
d_ans'45'ok_2802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_2802 v0 = coe d_ans'45'ok_2636 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec
d_exec_2804 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2246 -> T_LocState_920 -> T_LocState_920
d_exec_2804 v0 = coe d_exec_2684 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_2806 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'addr'45'at'45'resolved_2806 ~v0
  = du_exec'45'addr'45'at'45'resolved_2806
du_exec'45'addr'45'at'45'resolved_2806 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'addr'45'at'45'resolved_2806
  = coe du_exec'45'addr'45'at'45'resolved_2482
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_2808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'addr'45'in'45'block_2808 ~v0
  = du_exec'45'addr'45'in'45'block_2808
du_exec'45'addr'45'in'45'block_2808 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'addr'45'in'45'block_2808
  = coe du_exec'45'addr'45'in'45'block_2470
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_2810 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'load'45'at'45'resolved_2810 ~v0
  = du_exec'45'load'45'at'45'resolved_2810
du_exec'45'load'45'at'45'resolved_2810 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'load'45'at'45'resolved_2810
  = coe du_exec'45'load'45'at'45'resolved_2418
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-just
d_exec'45'load'45'just_2812 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_2812 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-nothing
d_exec'45'load'45'nothing_2814 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_2814 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_2816 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'load'45'via'45'resolved_2816 ~v0
  = du_exec'45'load'45'via'45'resolved_2816
du_exec'45'load'45'via'45'resolved_2816 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'load'45'via'45'resolved_2816
  = coe du_exec'45'load'45'via'45'resolved_2334
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-with-value
d_exec'45'load'45'with'45'value_2818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'load'45'with'45'value_2818 ~v0
  = du_exec'45'load'45'with'45'value_2818
du_exec'45'load'45'with'45'value_2818 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
du_exec'45'load'45'with'45'value_2818
  = coe du_exec'45'load'45'with'45'value_2322
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_2820 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'at'45'resolved_2820 v0
  = coe d_exec'45'store'45'at'45'resolved_2452 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-in-block
d_exec'45'store'45'in'45'block_2822 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'in'45'block_2822 v0
  = coe d_exec'45'store'45'in'45'block_2442 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_2824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'via'45'resolved_2824 v0
  = coe d_exec'45'store'45'via'45'resolved_2396 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.execList
d_execList_2826 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2246] -> T_LocState_920 -> T_LocState_920
d_execList_2826 v0 = coe d_execList_2718 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.frame-gate
d_frame'45'gate_2828 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_2828 v0 = coe d_frame'45'gate_2542 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.gate-or
d_gate'45'or_2830 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_2830 v0 = coe d_gate'45'or_2592 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.heap-gate
d_heap'45'gate_2832 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_2832 ~v0 = du_heap'45'gate_2832
du_heap'45'gate_2832 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_2832 = coe du_heap'45'gate_2562
-- Once.CCC.Machine.SMCore.ExecLemmas._.in-block?
d_in'45'block'63'_2834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_2834 ~v0 = du_in'45'block'63'_2834
du_in'45'block'63'_2834 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_2834 = coe du_in'45'block'63'_2434
-- Once.CCC.Machine.SMCore.ExecLemmas._.in-window
d_in'45'window_2836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_2836 v0 = coe d_in'45'window_2506 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.live-frames
d_live'45'frames_2838 ::
  T_AllocState_1248 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_2838 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1374 (coe v0))
         (coe d_frame'45'slots_1378 (coe v0)))
      (coe d_saved'45'frames_1376 (coe v0))
-- Once.CCC.Machine.SMCore.ExecLemmas._.live-size
d_live'45'size_2840 :: T_AllocState_1248 -> Integer -> Integer
d_live'45'size_2840 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1386 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1384 v0 v1)
-- Once.CCC.Machine.SMCore.ExecLemmas._.range-ok
d_range'45'ok_2842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_2842 v0 = coe d_range'45'ok_2608 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-at
d_rec'45'at_2844 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_2844 ~v0 = du_rec'45'at_2844
du_rec'45'at_2844 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_2844 = coe du_rec'45'at_2532
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-forget
d_rec'45'forget_2846 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_rec'45'forget_2846 ~v0 = du_rec'45'forget_2846
du_rec'45'forget_2846 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_rec'45'forget_2846 = coe du_rec'45'forget_2380
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-gate
d_rec'45'gate_2848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_2848 ~v0 = du_rec'45'gate_2848
du_rec'45'gate_2848 ::
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_2848 = coe du_rec'45'gate_2536
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-load
d_rec'45'load_2850 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_rec'45'load_2850 ~v0 = du_rec'45'load_2850
du_rec'45'load_2850 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_rec'45'load_2850 = coe du_rec'45'load_2364
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-load-value
d_rec'45'load'45'value_2852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> Bool -> T_LocState_920 -> T_LocState_920
d_rec'45'load'45'value_2852 ~v0 = du_rec'45'load'45'value_2852
du_rec'45'load'45'value_2852 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> Bool -> T_LocState_920 -> T_LocState_920
du_rec'45'load'45'value_2852 = coe du_rec'45'load'45'value_2346
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-store
d_rec'45'store_2854 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_rec'45'store_2854 v0 = coe d_rec'45'store_2406 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.same-frame
d_same'45'frame_2856 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_2856 ~v0 = du_same'45'frame_2856
du_same'45'frame_2856 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_2856 v0 v1 v2 = coe du_same'45'frame_2666 v1 v2
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate
d_stack'45'gate_2858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_2858 ~v0 = du_stack'45'gate_2858
du_stack'45'gate_2858 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_2858 = coe du_stack'45'gate_2522
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate-or
d_stack'45'gate'45'or_2860 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_2860 ~v0 = du_stack'45'gate'45'or_2860
du_stack'45'gate'45'or_2860 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_2860 v0 v1
  = coe du_stack'45'gate'45'or_2570 v0
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate-true
d_stack'45'gate'45'true_2862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_2862 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.resolved-readLoc
d_resolved'45'readLoc_2864 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 -> T_LocSourceExt_2198 -> Maybe T_StoredValue_64
d_resolved'45'readLoc_2864 ~v0 v1 v2
  = du_resolved'45'readLoc_2864 v1 v2
du_resolved'45'readLoc_2864 ::
  T_LocState_920 -> T_LocSourceExt_2198 -> Maybe T_StoredValue_64
du_resolved'45'readLoc_2864 v0 v1
  = let v2
          = coe
              du_resolveSourceExt_2216 (coe d_regs_940 (coe v0)) (coe v1) in
    coe
      (case coe v2 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> coe du_readLoc_1462 (coe v0) (coe v3)
         MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecLemmas.load-result
d_load'45'result_2894 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2198 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'result_2894 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-reg
d_load'45'preserves'45'reg_2964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2198 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'reg_2964 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-failed-resolve-preserves
d_load'45'failed'45'resolve'45'preserves_3040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2198 ->
  T_LocState_920 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'failed'45'resolve'45'preserves_3040 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-failed-read-preserves
d_load'45'failed'45'read'45'preserves_3070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2198 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'failed'45'read'45'preserves_3070 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-stackMem
d_load'45'preserves'45'stackMem_3126 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2198 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'stackMem_3126 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-heapMem
d_load'45'preserves'45'heapMem_3178 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2198 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'heapMem_3178 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-result
d_mov'45'result_3230 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'result_3230 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-reg
d_mov'45'preserves'45'reg_3246 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_920 ->
  T_AbstractReg_54 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'reg_3246 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-stackMem
d_mov'45'preserves'45'stackMem_3264 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'stackMem_3264 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-heapMem
d_mov'45'preserves'45'heapMem_3278 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'heapMem_3278 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-halted
d_load'45'preserves'45'halted_3296 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2198 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'halted_3296 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-no-halt
d_load'45'no'45'halt_3362 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2198 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'no'45'halt_3362 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.readLoc-stackMem-eq
d_readLoc'45'stackMem'45'eq_3386 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_readLoc'45'stackMem'45'eq_3386 = erased
-- Once.CCC.Machine.SMCore.FlatCtrl
d_FlatCtrl_3414 = ()
data T_FlatCtrl_3414
  = C_c'45'label_3416 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'jmp_3418 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'branch'45'tag'45'zero_3420 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'branch'45'reg_3422 T_Cond_778 Bool
                              MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'entry_3424 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
                      Integer |
    C_c'45'ret_3426 Integer |
    C_c'45'call'45'fn_3428 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 |
    C_c'45'start_3430 Integer Integer | C_c'45'leave_3432
-- Once.CCC.Machine.SMCore.rec-size
d_rec'45'size_3440 :: Integer
d_rec'45'size_3440 = coe (64 :: Integer)
-- Once.CCC.Machine.SMCore.RecW
d_RecW_3442 :: Integer -> ()
d_RecW_3442 = erased
-- Once.CCC.Machine.SMCore.recw-<
d_recw'45''60'_3448 ::
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_recw'45''60'_3448 ~v0 v1 = du_recw'45''60'_3448 v1
du_recw'45''60'_3448 ::
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_recw'45''60'_3448 v0 = coe v0
-- Once.CCC.Machine.SMCore.start-stack-words
d_start'45'stack'45'words_3454 :: Integer
d_start'45'stack'45'words_3454 = coe (32768 :: Integer)
-- Once.CCC.Machine.SMCore.Room
d_Room_3456 = ()
data T_Room_3456 = C_room_3466 Integer Integer
-- Once.CCC.Machine.SMCore.Room.room-h
d_room'45'h_3462 :: T_Room_3456 -> Integer
d_room'45'h_3462 v0
  = case coe v0 of
      C_room_3466 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Room.room-s
d_room'45's_3464 :: T_Room_3456 -> Integer
d_room'45's_3464 v0
  = case coe v0 of
      C_room_3466 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Place
d_Place_3468 = ()
data T_Place_3468
  = C_p'45'slot_3470 Integer |
    C_p'45'at_3472 T_AbstractReg_54 Integer | C_p'45'rec_3474 Integer
-- Once.CCC.Machine.SMCore.Src
d_Src_3476 = ()
data T_Src_3476
  = C_s'45'reg_3478 T_AbstractReg_54 |
    C_s'45'word_3480 T_Place_3468 | C_s'45'addr'45'slot_3482 Integer |
    C_s'45'addr'45'at_3484 T_AbstractReg_54 Integer |
    C_s'45'tag_3486 Integer |
    C_s'45'const_3492 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                      MAlonzo.Code.Once.Type.T_FitsInReg_24 AgdaAny |
    C_s'45'code_3494 MAlonzo.Code.Once.CCC.Label.T_LabelId_6
-- Once.CCC.Machine.SMCore.AbstractInstr
d_AbstractInstr_3496 = ()
data T_AbstractInstr_3496
  = C_instr'45'load_3498 T_Src_3476 T_AbstractReg_54 |
    C_instr'45'store_3500 T_AbstractReg_54 T_Place_3468 |
    C_instr'45'call'45'closure_3502 |
    C_instr'45'sigop_3508 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                          MAlonzo.Code.Once.Spec.Type.T_Ty_8
                          MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 |
    C_instr'45'save'45'closure'45'reg_3510 |
    C_instr'45'alloc'45'heap_3512 Integer |
    C_instr'45'reg'45'op_3514 T_RegOp_784 |
    C_instr'45'ctrl_3516 T_FlatCtrl_3414 |
    C_instr'45'free'45'heap_3518 Integer |
    C_instr'45'room_3520 T_Room_3456 |
    C_instr'45'free'45'chain_3522 Integer
-- Once.CCC.Machine.SMCore.free-link
d_free'45'link_3524 :: Integer
d_free'45'link_3524 = coe (0 :: Integer)
-- Once.CCC.Machine.SMCore.CallI
d_CallI_3580 :: T_AbstractInstr_3496 -> ()
d_CallI_3580 = erased
-- Once.CCC.Machine.SMCore.AbstractTrace
d_AbstractTrace_3582 :: ()
d_AbstractTrace_3582 = erased
-- Once.CCC.Machine.SMCore.CompUnit
d_CompUnit_3584 = ()
data T_CompUnit_3584
  = C_unit_3598 Integer [T_AbstractInstr_3496]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.CCC.Machine.SMCore.CompUnit.entry-budget
d_entry'45'budget_3592 :: T_CompUnit_3584 -> Integer
d_entry'45'budget_3592 v0
  = case coe v0 of
      C_unit_3598 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.CompUnit.entry
d_entry_3594 :: T_CompUnit_3584 -> [T_AbstractInstr_3496]
d_entry_3594 v0
  = case coe v0 of
      C_unit_3598 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.CompUnit.blocks
d_blocks_3596 ::
  T_CompUnit_3584 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_blocks_3596 v0
  = case coe v0 of
      C_unit_3598 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.block-layout
d_block'45'layout_3600 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [T_AbstractInstr_3496]
d_block'45'layout_3600 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       C_instr'45'ctrl_3516
                       (coe
                          C_c'45'entry_3424
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v1))
                          (coe v3)))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe C_instr'45'ctrl_3516 (coe C_c'45'ret_3426 (coe v3)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.blocks-layout
d_blocks'45'layout_3608 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [T_AbstractInstr_3496]
d_blocks'45'layout_3608 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_block'45'layout_3600 (coe v1))
             (coe d_blocks'45'layout_3608 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.blocks-layout-++
d_blocks'45'layout'45''43''43'_3618 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_blocks'45'layout'45''43''43'_3618 = erased
-- Once.CCC.Machine.SMCore.link
d_link_3630 :: T_CompUnit_3584 -> [T_AbstractInstr_3496]
d_link_3630 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3594 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            C_instr'45'ctrl_3516
            (coe C_c'45'ret_3426 (coe d_entry'45'budget_3592 (coe v0))))
         (coe d_blocks'45'layout_3608 (coe d_blocks_3596 (coe v0))))
-- Once.CCC.Machine.SMCore.link-top
d_link'45'top_3634 :: T_CompUnit_3584 -> [T_AbstractInstr_3496]
d_link'45'top_3634 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3594 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe C_instr'45'ctrl_3516 (coe C_c'45'leave_3432))
         (coe d_blocks'45'layout_3608 (coe d_blocks_3596 (coe v0))))
-- Once.CCC.Machine.SMCore.link-pre
d_link'45'pre_3638 ::
  T_CompUnit_3584 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> [T_AbstractInstr_3496]
d_link'45'pre_3638 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3594 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            C_instr'45'ctrl_3516
            (coe C_c'45'ret_3426 (coe d_entry'45'budget_3592 (coe v0))))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe d_blocks'45'layout_3608 (coe v1))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  C_instr'45'ctrl_3516
                  (coe
                     C_c'45'entry_3424
                     (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
                     (coe v3)))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Machine.SMCore.link-post
d_link'45'post_3648 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [T_AbstractInstr_3496]
d_link'45'post_3648 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe C_instr'45'ctrl_3516 (coe C_c'45'ret_3426 (coe v1)))
      (coe d_blocks'45'layout_3608 (coe v0))
-- Once.CCC.Machine.SMCore.link-block-split
d_link'45'block'45'split_3666 ::
  T_CompUnit_3584 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_AbstractInstr_3496] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_link'45'block'45'split_3666 = erased
-- Once.CCC.Machine.SMCore._.inner
d_inner_3686 ::
  T_CompUnit_3584 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_AbstractInstr_3496] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inner_3686 = erased
-- Once.CCC.Machine.SMCore.in-memory?
d_in'45'memory'63'_3694 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Bool
d_in'45'memory'63'_3694 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.in-memory-nofit
d_in'45'memory'45'nofit_3706 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_in'45'memory'45'nofit_3706 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame
d_clear'45'frame_3776 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_3776 v0 = coe d_clear'45'frame_1518 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame-aux
d_clear'45'frame'45'aux_3778 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_3778 ~v0 = du_clear'45'frame'45'aux_3778
du_clear'45'frame'45'aux_3778 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_3778 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1512 v4 v5 v6
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame-just
d_clear'45'frame'45'just_3780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_3780 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.clearBlock
d_clearBlock_3782 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_3782 ~v0 = du_clearBlock_3782
du_clearBlock_3782 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_3782 = coe du_clearBlock_1634
-- Once.CCC.Machine.SMCore.AbstractExec._.clearBlock-aux
d_clearBlock'45'aux_3784 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_3784 ~v0 = du_clearBlock'45'aux_3784
du_clearBlock'45'aux_3784 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_3784 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1630 v2 v3
-- Once.CCC.Machine.SMCore.AbstractExec._.forgetHeapMem
d_forgetHeapMem_3786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_3786 ~v0 = du_forgetHeapMem_3786
du_forgetHeapMem_3786 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_3786 = coe du_forgetHeapMem_1618
-- Once.CCC.Machine.SMCore.AbstractExec._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_3788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_3788 ~v0 = du_forgetHeapMem'45'aux_3788
du_forgetHeapMem'45'aux_3788 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_3788 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1614 v2 v3
-- Once.CCC.Machine.SMCore.AbstractExec._.readHeapLoc
d_readHeapLoc_3790 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_3790 v0 v1 = coe d_heapMem_944 v0 v1
-- Once.CCC.Machine.SMCore.AbstractExec._.readLoc
d_readLoc_3792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_3792 ~v0 = du_readLoc_3792
du_readLoc_3792 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_3792 = coe du_readLoc_1462
-- Once.CCC.Machine.SMCore.AbstractExec._.readStackLoc
d_readStackLoc_3794 ::
  T_LocState_920 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_3794 v0 v1 v2 = coe d_stackMem_942 v0 v1 v2
-- Once.CCC.Machine.SMCore.AbstractExec._.writeHeapMem
d_writeHeapMem_3796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_3796 ~v0 = du_writeHeapMem_3796
du_writeHeapMem_3796 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_3796 = coe du_writeHeapMem_1600
-- Once.CCC.Machine.SMCore.AbstractExec._.writeHeapMem-aux
d_writeHeapMem'45'aux_3798 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_3798 ~v0 = du_writeHeapMem'45'aux_3798
du_writeHeapMem'45'aux_3798 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_3798 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1594 v2 v3 v4
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc
d_writeLoc_3800 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920
d_writeLoc_3800 v0 = coe d_writeLoc_1660 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-halted
d_writeLoc'45'halted_3802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_3802 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_3804 ::
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_3804 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_3806 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_3806 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_3808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_920 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_3808 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_3810 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_3810 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-regs
d_writeLoc'45'regs_3812 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_3812 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_3814 ::
  T_LocState_920 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_3814 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLocToHeap
d_writeLocToHeap_3816 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_920
d_writeLocToHeap_3816 ~v0 = du_writeLocToHeap_3816
du_writeLocToHeap_3816 ::
  T_LocState_920 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_920
du_writeLocToHeap_3816 = coe du_writeLocToHeap_1652
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLocToStack
d_writeLocToStack_3818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_920
d_writeLocToStack_3818 v0 = coe d_writeLocToStack_1642 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeStackMem
d_writeStackMem_3820 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_3820 v0 = coe d_writeStackMem_1490 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeStackMem-aux
d_writeStackMem'45'aux_3822 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_3822 ~v0 = du_writeStackMem'45'aux_3822
du_writeStackMem'45'aux_3822 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_3822 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1482 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.AbstractExec._.after-arg
d_after'45'arg_3826 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_3826 v0 = coe d_after'45'arg_2670 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.ans-ok
d_ans'45'ok_3828 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_3828 v0 = coe d_ans'45'ok_2636 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec
d_exec_3830 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2246 -> T_LocState_920 -> T_LocState_920
d_exec_3830 v0 = coe d_exec_2684 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_3832 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'addr'45'at'45'resolved_3832 ~v0
  = du_exec'45'addr'45'at'45'resolved_3832
du_exec'45'addr'45'at'45'resolved_3832 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'addr'45'at'45'resolved_3832
  = coe du_exec'45'addr'45'at'45'resolved_2482
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_3834 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'addr'45'in'45'block_3834 ~v0
  = du_exec'45'addr'45'in'45'block_3834
du_exec'45'addr'45'in'45'block_3834 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'addr'45'in'45'block_3834
  = coe du_exec'45'addr'45'in'45'block_2470
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_3836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'load'45'at'45'resolved_3836 ~v0
  = du_exec'45'load'45'at'45'resolved_3836
du_exec'45'load'45'at'45'resolved_3836 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'load'45'at'45'resolved_3836
  = coe du_exec'45'load'45'at'45'resolved_2418
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-just
d_exec'45'load'45'just_3838 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_3838 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-nothing
d_exec'45'load'45'nothing_3840 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_920 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_3840 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_3842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_exec'45'load'45'via'45'resolved_3842 ~v0
  = du_exec'45'load'45'via'45'resolved_3842
du_exec'45'load'45'via'45'resolved_3842 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_exec'45'load'45'via'45'resolved_3842
  = coe du_exec'45'load'45'via'45'resolved_2334
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-with-value
d_exec'45'load'45'with'45'value_3844 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'load'45'with'45'value_3844 ~v0
  = du_exec'45'load'45'with'45'value_3844
du_exec'45'load'45'with'45'value_3844 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
du_exec'45'load'45'with'45'value_3844
  = coe du_exec'45'load'45'with'45'value_2322
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_3846 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'at'45'resolved_3846 v0
  = coe d_exec'45'store'45'at'45'resolved_2452 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-in-block
d_exec'45'store'45'in'45'block_3848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'in'45'block_3848 v0
  = coe d_exec'45'store'45'in'45'block_2442 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_3850 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_exec'45'store'45'via'45'resolved_3850 v0
  = coe d_exec'45'store'45'via'45'resolved_2396 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.execList
d_execList_3852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2246] -> T_LocState_920 -> T_LocState_920
d_execList_3852 v0 = coe d_execList_2718 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.frame-gate
d_frame'45'gate_3854 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_3854 v0 = coe d_frame'45'gate_2542 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.gate-or
d_gate'45'or_3856 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_3856 v0 = coe d_gate'45'or_2592 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.heap-gate
d_heap'45'gate_3858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_3858 ~v0 = du_heap'45'gate_3858
du_heap'45'gate_3858 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_3858 = coe du_heap'45'gate_2562
-- Once.CCC.Machine.SMCore.AbstractExec._.in-block?
d_in'45'block'63'_3860 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_3860 ~v0 = du_in'45'block'63'_3860
du_in'45'block'63'_3860 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_3860 = coe du_in'45'block'63'_2434
-- Once.CCC.Machine.SMCore.AbstractExec._.in-window
d_in'45'window_3862 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_3862 v0 = coe d_in'45'window_2506 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.live-frames
d_live'45'frames_3864 ::
  T_AllocState_1248 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_3864 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1374 (coe v0))
         (coe d_frame'45'slots_1378 (coe v0)))
      (coe d_saved'45'frames_1376 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.live-size
d_live'45'size_3866 :: T_AllocState_1248 -> Integer -> Integer
d_live'45'size_3866 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1386 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1384 v0 v1)
-- Once.CCC.Machine.SMCore.AbstractExec._.range-ok
d_range'45'ok_3868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_3868 v0 = coe d_range'45'ok_2608 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-at
d_rec'45'at_3870 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_3870 ~v0 = du_rec'45'at_3870
du_rec'45'at_3870 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_3870 = coe du_rec'45'at_2532
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-forget
d_rec'45'forget_3872 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_rec'45'forget_3872 ~v0 = du_rec'45'forget_3872
du_rec'45'forget_3872 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_rec'45'forget_3872 = coe du_rec'45'forget_2380
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-gate
d_rec'45'gate_3874 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_3874 ~v0 = du_rec'45'gate_3874
du_rec'45'gate_3874 ::
  T_AllocState_1248 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_3874 = coe du_rec'45'gate_2536
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-load
d_rec'45'load_3876 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_rec'45'load_3876 ~v0 = du_rec'45'load_3876
du_rec'45'load_3876 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
du_rec'45'load_3876 = coe du_rec'45'load_2364
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-load-value
d_rec'45'load'45'value_3878 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> Bool -> T_LocState_920 -> T_LocState_920
d_rec'45'load'45'value_3878 ~v0 = du_rec'45'load'45'value_3878
du_rec'45'load'45'value_3878 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> Bool -> T_LocState_920 -> T_LocState_920
du_rec'45'load'45'value_3878 = coe du_rec'45'load'45'value_2346
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-store
d_rec'45'store_3880 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_920 -> T_LocState_920
d_rec'45'store_3880 v0 = coe d_rec'45'store_2406 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.same-frame
d_same'45'frame_3882 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_3882 ~v0 = du_same'45'frame_3882
du_same'45'frame_3882 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_3882 v0 v1 v2 = coe du_same'45'frame_2666 v1 v2
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate
d_stack'45'gate_3884 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_3884 ~v0 = du_stack'45'gate_3884
du_stack'45'gate_3884 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_3884 = coe du_stack'45'gate_2522
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate-or
d_stack'45'gate'45'or_3886 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_3886 ~v0 = du_stack'45'gate'45'or_3886
du_stack'45'gate'45'or_3886 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_3886 v0 v1
  = coe du_stack'45'gate'45'or_2570 v0
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate-true
d_stack'45'gate'45'true_3888 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_3888 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-with-value
d_exec'45'load'45'from'45'slot'45'with'45'value_3890 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'load'45'from'45'slot'45'with'45'value_3890 ~v0 v1 v2 v3
  = du_exec'45'load'45'from'45'slot'45'with'45'value_3890 v1 v2 v3
du_exec'45'load'45'from'45'slot'45'with'45'value_3890 ::
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'load'45'from'45'slot'45'with'45'value_3890 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_exec'45'load'45'with'45'value_2322 (coe C_Output_58) v0 v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-with-value
d_exec'45'restore'45'input'45'with'45'value_3898 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'restore'45'input'45'with'45'value_3898 ~v0 v1 v2 v3
  = du_exec'45'restore'45'input'45'with'45'value_3898 v1 v2 v3
du_exec'45'restore'45'input'45'with'45'value_3898 ::
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'restore'45'input'45'with'45'value_3898 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_exec'45'load'45'with'45'value_2322 (coe C_Input1_56) v0 v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-just
d_exec'45'load'45'from'45'slot'45'just_3912 ::
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'from'45'slot'45'just_3912 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-nothing
d_exec'45'load'45'from'45'slot'45'nothing_3918 ::
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'from'45'slot'45'nothing_3918 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-just
d_exec'45'restore'45'input'45'just_3926 ::
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'restore'45'input'45'just_3926 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-nothing
d_exec'45'restore'45'input'45'nothing_3932 ::
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'restore'45'input'45'nothing_3932 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.unit-storedvalue
d_unit'45'storedvalue_3934 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64
d_unit'45'storedvalue_3934 ~v0 = du_unit'45'storedvalue_3934
du_unit'45'storedvalue_3934 :: T_StoredValue_64
du_unit'45'storedvalue_3934
  = coe
      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.combine-typed
d_combine'45'typed_3940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe AgdaAny ->
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_combine'45'typed_3940 ~v0 ~v1 ~v2 v3 v4
  = du_combine'45'typed_3940 v3 v4
du_combine'45'typed_3940 ::
  Maybe AgdaAny ->
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_combine'45'typed_3940 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> case coe v1 of
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v3) (coe v4))
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-int
d_readTyped'45'int_3946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 -> Maybe Integer
d_readTyped'45'int_3946 ~v0 v1 = du_readTyped'45'int_3946 v1
du_readTyped'45'int_3946 :: Maybe T_StoredValue_64 -> Maybe Integer
du_readTyped'45'int_3946 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_SV'45'Ptr_68 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Tag_70 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Lit_74 v2 v3 v4
               -> case coe v3 of
                    MAlonzo.Code.Once.Type.C_fits'45'int_26
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                    MAlonzo.Code.Once.Type.C_fits'45'float_28
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_SV'45'Code_76 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-float
d_readTyped'45'float_3950 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 -> Maybe Integer
d_readTyped'45'float_3950 ~v0 v1 = du_readTyped'45'float_3950 v1
du_readTyped'45'float_3950 ::
  Maybe T_StoredValue_64 -> Maybe Integer
du_readTyped'45'float_3950 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> case coe v1 of
             C_SV'45'Ptr_68 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Tag_70 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Lit_74 v2 v3 v4
               -> case coe v3 of
                    MAlonzo.Code.Once.Type.C_fits'45'int_26
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                    MAlonzo.Code.Once.Type.C_fits'45'float_28
                      -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v4)
                    _ -> MAlonzo.RTE.mazUnreachableError
             C_SV'45'Code_76 v2
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-cell
d_readTyped'45'cell_3956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 -> Maybe AgdaAny
d_readTyped'45'cell_3956 ~v0 ~v1 v2 v3 v4
  = du_readTyped'45'cell_3956 v2 v3 v4
du_readTyped'45'cell_3956 ::
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 -> Maybe AgdaAny
du_readTyped'45'cell_3956 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> case coe v3 of
             C_SV'45'Ptr_68 v4 -> coe v0 v4
             C_SV'45'Tag_70 v4 -> coe v1 v3
             C_SV'45'Lit_74 v4 v5 v6 -> coe v1 v3
             C_SV'45'Code_76 v4 -> coe v1 v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-pair
d_readTyped'45'pair_3992 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_readTyped'45'pair_3992 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_readTyped'45'pair_3992 v3 v4 v5 v6 v7 v8
du_readTyped'45'pair_3992 ::
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_readTyped'45'pair_3992 v0 v1 v2 v3 v4 v5
  = coe
      du_combine'45'typed_3940
      (coe du_readTyped'45'cell_3956 (coe v0) (coe v2) (coe v4))
      (coe du_readTyped'45'cell_3956 (coe v1) (coe v3) (coe v5))
-- Once.CCC.Machine.SMCore.AbstractExec.readReg-typed
d_readReg'45'typed_4008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_StoredValue_64 -> Maybe AgdaAny
d_readReg'45'typed_4008 ~v0 v1 v2 = du_readReg'45'typed_4008 v1 v2
du_readReg'45'typed_4008 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_StoredValue_64 -> Maybe AgdaAny
du_readReg'45'typed_4008 v0 v1
  = let v2 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         MAlonzo.Code.Once.Spec.Type.C_Int_32
           -> case coe v1 of
                C_SV'45'Lit_74 v3 v4 v5
                  -> case coe v4 of
                       MAlonzo.Code.Once.Type.C_fits'45'int_26
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
                       _ -> coe v2
                _ -> coe v2
         MAlonzo.Code.Once.Spec.Type.C_Float_34
           -> case coe v1 of
                C_SV'45'Lit_74 v3 v4 v5
                  -> case coe v4 of
                       MAlonzo.Code.Once.Type.C_fits'45'float_28
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v5)
                       _ -> coe v2
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped-sum
d_readTyped'45'sum_4018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_readTyped'45'sum_4018 ~v0 ~v1 ~v2 v3 v4 v5 v6
  = du_readTyped'45'sum_4018 v3 v4 v5 v6
du_readTyped'45'sum_4018 ::
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_readTyped'45'sum_4018 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             C_SV'45'Ptr_68 v5
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Tag_70 v5
               -> case coe v5 of
                    0 -> coe
                           MAlonzo.Code.Data.Maybe.Base.du_map_64
                           (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38) (coe v0 v3)
                    1 -> coe
                           MAlonzo.Code.Data.Maybe.Base.du_map_64
                           (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42) (coe v1 v3)
                    _ -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Lit_74 v5 v6 v7
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             C_SV'45'Code_76 v5
               -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.tsize
d_tsize_4062 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
d_tsize_4062 ~v0 v1 = du_tsize_4062 v1
du_tsize_4062 :: MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
du_tsize_4062 v0
  = let v1 = 1 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe (0 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe (0 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe
                addInt (coe du_tsize_4062 (coe v2)) (coe du_tsize_4062 (coe v3))
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe du_tsize_4062 (coe v2)) (coe du_tsize_4062 (coe v3)))
         MAlonzo.Code.Once.Spec.Type.C_Int_32 -> coe (1 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C_Float_34 -> coe (1 :: Integer)
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped
d_readTyped_4074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> Maybe AgdaAny
d_readTyped_4074 ~v0 v1 v2 v3 = du_readTyped_4074 v1 v2 v3
du_readTyped_4074 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> Maybe AgdaAny
du_readTyped_4074 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v4 v5
           -> coe
                du_combine'45'typed_3940
                (coe du_readTyped_4074 (coe v4) (coe v1) (coe v2))
                (coe
                   du_readTyped_4074 (coe v5)
                   (coe du_offsetLoc_90 (coe v1) (coe du_tsize_4062 (coe v4)))
                   (coe v2))
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v4 v5
           -> coe
                du_readTyped'45'sum_4018
                (coe
                   (\ v6 ->
                      coe
                        du_readTyped_4074 (coe v4) (coe du_sucLoc_80 (coe v1)) (coe v2)))
                (coe
                   (\ v6 ->
                      coe
                        du_readTyped_4074 (coe v5) (coe du_sucLoc_80 (coe v1)) (coe v2)))
                (coe du_readLoc_1462 (coe v2) (coe v1))
                (coe du_readLoc_1462 (coe v2) (coe du_sucLoc_80 (coe v1)))
         MAlonzo.Code.Once.Spec.Type.C_Int_32
           -> coe
                du_readTyped'45'int_3946 (coe du_readLoc_1462 (coe v2) (coe v1))
         MAlonzo.Code.Once.Spec.Type.C_Float_34
           -> coe
                du_readTyped'45'float_3950 (coe du_readLoc_1462 (coe v2) (coe v1))
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.AbstractExec.zero-word
d_zero'45'word_4112 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64
d_zero'45'word_4112 ~v0 = du_zero'45'word_4112
du_zero'45'word_4112 :: T_StoredValue_64
du_zero'45'word_4112
  = coe
      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.writeZeros
d_writeZeros_4114 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_writeZeros_4114 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_writeZeros_4114 (coe v0) (coe v4) (coe du_sucLoc_80 (coe v2))
                (coe
                   d_writeLoc_1660 (coe v0) (coe v3) (coe v2)
                   (coe du_zero'45'word_4112)))
-- Once.CCC.Machine.SMCore.AbstractExec.writeTyped
d_writeTyped_4128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> T_LocState_920
d_writeTyped_4128 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v4
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    d_writeTyped_4128 (coe v0) (coe v6) (coe v8)
                    (coe du_offsetLoc_90 (coe v3) (coe du_tsize_4062 (coe v5)))
                    (coe
                       d_writeTyped_4128 (coe v0) (coe v5) (coe v7) (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v5 v6
        -> case coe v2 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
               -> coe
                    d_writeZeros_4114 (coe v0)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4062 (coe v5)) (coe du_tsize_4062 (coe v6)))
                       (coe du_tsize_4062 (coe v5)))
                    (coe
                       du_offsetLoc_90 (coe v3)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4062 (coe v5))))
                    (coe
                       d_writeTyped_4128 (coe v0) (coe v5) (coe v7)
                       (coe du_sucLoc_80 (coe v3))
                       (coe
                          d_writeLoc_1660 (coe v0) (coe v4) (coe v3)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer)))))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
               -> coe
                    d_writeZeros_4114 (coe v0)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4062 (coe v5)) (coe du_tsize_4062 (coe v6)))
                       (coe du_tsize_4062 (coe v6)))
                    (coe
                       du_offsetLoc_90 (coe v3)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4062 (coe v6))))
                    (coe
                       d_writeTyped_4128 (coe v0) (coe v6) (coe v7)
                       (coe du_sucLoc_80 (coe v3))
                       (coe
                          d_writeLoc_1660 (coe v0) (coe v4) (coe v3)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe
             d_writeLoc_1660 (coe v0) (coe v4) (coe v3)
             (coe
                C_SV'45'Lit_74 (coe v1)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v2))
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             d_writeLoc_1660 (coe v0) (coe v4) (coe v3)
             (coe
                C_SV'45'Lit_74 (coe v1)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v2))
      _ -> coe v4
-- Once.CCC.Machine.SMCore.AbstractExec.PlainWord
d_PlainWord_4182 a0 a1 = ()
data T_PlainWord_4182 = C_pw'45'lit_4190 | C_pw'45'tag_4194
-- Once.CCC.Machine.SMCore.AbstractExec.zeros-keeps
d_zeros'45'keeps_4210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 -> ()) ->
  (T_LocState_920 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4182 -> AgdaAny -> AgdaAny) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> AgdaAny -> AgdaAny
d_zeros'45'keeps_4210 v0 ~v1 v2 v3 v4 v5 v6
  = du_zeros'45'keeps_4210 v0 v2 v3 v4 v5 v6
du_zeros'45'keeps_4210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4182 -> AgdaAny -> AgdaAny) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> AgdaAny -> AgdaAny
du_zeros'45'keeps_4210 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      0 -> coe v5
      _ -> let v6 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_zeros'45'keeps_4210 (coe v0) (coe v1) (coe v6)
                (coe du_sucLoc_80 (coe v3))
                (coe
                   d_writeLoc_1660 (coe v0) (coe v4) (coe v3)
                   (coe
                      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26)
                      (coe (0 :: Integer))))
                (coe
                   v1 v4 v3
                   (coe
                      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer)))
                   (coe C_pw'45'lit_4190) v5))
-- Once.CCC.Machine.SMCore.AbstractExec.writeTyped-keeps
d_writeTyped'45'keeps_4250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 -> ()) ->
  (T_LocState_920 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4182 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> AgdaAny -> AgdaAny
d_writeTyped'45'keeps_4250 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_writeTyped'45'keeps_4250 v0 v2 v3 v4 v5 v6 v7
du_writeTyped'45'keeps_4250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4182 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_920 -> AgdaAny -> AgdaAny
du_writeTyped'45'keeps_4250 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      MAlonzo.Code.Once.Spec.Type.C_var_16 v7 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_writeTyped'45'keeps_4250 (coe v0) (coe v1) (coe v8) (coe v10)
                    (coe du_offsetLoc_90 (coe v4) (coe du_tsize_4062 (coe v7)))
                    (coe
                       d_writeTyped_4128 (coe v0) (coe v7) (coe v9) (coe v4) (coe v5))
                    (coe
                       du_writeTyped'45'keeps_4250 (coe v0) (coe v1) (coe v7) (coe v9)
                       (coe v4) (coe v5) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
               -> coe
                    du_zeros'45'keeps_4210 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4062 (coe v7)) (coe du_tsize_4062 (coe v8)))
                       (coe du_tsize_4062 (coe v7)))
                    (coe
                       du_offsetLoc_90 (coe v4)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4062 (coe v7))))
                    (coe
                       d_writeTyped_4128 (coe v0) (coe v7) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1660 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer)))))
                    (coe
                       du_writeTyped'45'keeps_4250 (coe v0) (coe v1) (coe v7) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1660 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer))))
                       (coe
                          v1 v5 v4 (coe C_SV'45'Tag_70 (coe (0 :: Integer)))
                          (coe C_pw'45'tag_4194) v6))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
               -> coe
                    du_zeros'45'keeps_4210 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4062 (coe v7)) (coe du_tsize_4062 (coe v8)))
                       (coe du_tsize_4062 (coe v8)))
                    (coe
                       du_offsetLoc_90 (coe v4)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4062 (coe v8))))
                    (coe
                       d_writeTyped_4128 (coe v0) (coe v8) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1660 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer)))))
                    (coe
                       du_writeTyped'45'keeps_4250 (coe v0) (coe v1) (coe v8) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1660 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer))))
                       (coe
                          v1 v5 v4 (coe C_SV'45'Tag_70 (coe (1 :: Integer)))
                          (coe C_pw'45'tag_4194) v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'8658''91'_'93'__26 v7 v8 v9
        -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_μ_28 v7 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_ν_30 v7 v8 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe
             v1 v5 v4
             (coe
                C_SV'45'Lit_74 (coe v2)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v3))
             (coe C_pw'45'lit_4190) v6
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             v1 v5 v4
             (coe
                C_SV'45'Lit_74 (coe v2)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v3))
             (coe C_pw'45'lit_4190) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.structured-pure-sigop-output
d_structured'45'pure'45'sigop'45'output_4402 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> T_StoredValue_64
d_structured'45'pure'45'sigop'45'output_4402 ~v0 ~v1 ~v2 ~v3 v4
  = du_structured'45'pure'45'sigop'45'output_4402 v4
du_structured'45'pure'45'sigop'45'output_4402 ::
  T_LocState_920 -> T_StoredValue_64
du_structured'45'pure'45'sigop'45'output_4402 v0
  = coe du_readReg_172 (coe d_regs_940 (coe v0)) (coe C_Output_58)
-- Once.CCC.Machine.SMCore.AbstractExec.decode-at
d_decode'45'at_4410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  T_StoredValue_64 -> T_LocState_920 -> Maybe AgdaAny
d_decode'45'at_4410 ~v0 v1 v2 v3 v4
  = du_decode'45'at_4410 v1 v2 v3 v4
du_decode'45'at_4410 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  T_StoredValue_64 -> T_LocState_920 -> Maybe AgdaAny
du_decode'45'at_4410 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
           -> case coe v2 of
                C_SV'45'Lit_74 v5 v6 v7
                  -> case coe v6 of
                       MAlonzo.Code.Once.Type.C_fits'45'int_26
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
           -> case coe v2 of
                C_SV'45'Lit_74 v5 v6 v7
                  -> case coe v6 of
                       MAlonzo.Code.Once.Type.C_fits'45'float_28
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v7)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v9 v10
                  -> case coe v2 of
                       C_SV'45'Ptr_68 v11
                         -> coe du_readTyped_4074 (coe v0) (coe v11) (coe v3)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v9 v10
                  -> case coe v2 of
                       C_SV'45'Ptr_68 v11
                         -> coe du_readTyped_4074 (coe v0) (coe v11) (coe v3)
                       _ -> coe v4
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.events-at-arg
d_events'45'at'45'arg_4432 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_events'45'at'45'arg_4432 ~v0 v1 ~v2 v3 v4
  = du_events'45'at'45'arg_4432 v1 v3 v4
du_events'45'at'45'arg_4432 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_events'45'at'45'arg_4432 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.IR.Semantics.Event.C_mk'45'event_76
                (MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v1)) v0 v3)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.machine-events
d_machine'45'events_4446 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_machine'45'events_4446 ~v0 v1 ~v2 v3 v4
  = du_machine'45'events_4446 v1 v3 v4
du_machine'45'events_4446 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_machine'45'events_4446 v0 v1 v2
  = coe
      du_events'45'at'45'arg_4432 (coe v0) (coe v1)
      (coe
         du_decode'45'at_4410 (coe v0)
         (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v1))
         (coe du_readReg_172 (coe d_regs_940 (coe v2)) (coe C_Input1_56))
         (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-ans-at
d_call'45'sigop'45'ans'45'at_4458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Maybe AgdaAny -> T_StoredValue_64
d_call'45'sigop'45'ans'45'at_4458 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_SV'45'Lit_74 (coe v2) (coe v5)
             (coe
                MAlonzo.Code.Once.IR.Semantics.Boundary.du_atTarget_62
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_218 (coe v0))
                (coe v2)
                (coe
                   MAlonzo.Code.Once.IR.Semantics.Trace.d_answer_208
                   (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_164 (coe v0))
                   (d_ev'45'log_948 (coe v4))
                   (coe
                      MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
                      (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)) (coe v1)
                      (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3)) (coe v2))
                   v6 v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_unit'45'storedvalue_3934
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-ans
d_call'45'sigop'45'ans_4488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  T_StoredValue_64
d_call'45'sigop'45'ans_4488 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           d_call'45'sigop'45'ans'45'at_4458 (coe v0) (coe v1) (coe v2)
                           (coe v3) (coe v4) (coe v5) (coe v9)
                           (coe
                              du_decode'45'at_4410 (coe v1)
                              (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3))
                              (coe du_readReg_172 (coe d_regs_940 (coe v4)) (coe C_Input1_56))
                              (coe v4))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe seq (coe v8) (coe du_unit'45'storedvalue_3934)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-dec
d_call'45'sigop'45'dec_4510 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_call'45'sigop'45'dec_4510 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.Contract.d__'8712'K'63'__106
      (MAlonzo.Code.Once.IR.Semantics.Trace.d_callKey_180
         (coe
            MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
            (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)) (coe v1)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3)) (coe v2)))
      (MAlonzo.Code.Once.IR.Semantics.Trace.d_calls_196
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_164 (coe v0)))
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-val
d_call'45'sigop'45'val_4522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 -> T_StoredValue_64
d_call'45'sigop'45'val_4522 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_call'45'sigop'45'ans_4488 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v6)
             (coe
                d_call'45'sigop'45'dec_4510 (coe v0) (coe v1) (coe v2) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_readReg_172 (coe d_regs_940 (coe v4)) (coe C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-output
d_call'45'sigop'45'output_4538 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> T_StoredValue_64
d_call'45'sigop'45'output_4538 v0 v1 v2 v3 v4
  = coe
      d_call'45'sigop'45'val_4522 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4)
      (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-output
d_pure'45'sigop'45'output_4550 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> T_StoredValue_64
d_pure'45'sigop'45'output_4550 v0 v1 v2 v3 v4
  = coe
      d_pure'45'sigop'45'out'45'aux_4580 (coe v0) (coe v1) (coe v2)
      (coe v3) (coe v4)
      (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v2))
      (coe
         du_sv'45'as'45'loc_2210
         (coe du_readReg_172 (coe d_regs_940 (coe v4)) (coe C_Input1_56)))
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-out-val
d_pure'45'sigop'45'out'45'val_4556 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe AgdaAny -> T_StoredValue_64
d_pure'45'sigop'45'out'45'val_4556 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_res'45'sv_4560 (coe v2) (coe v4)
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_214 (coe v0)) v3
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_218
                   (coe v0))
                v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_unit'45'storedvalue_3934
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.res-sv
d_res'45'sv_4560 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
d_res'45'sv_4560 ~v0 v1 v2 v3 = du_res'45'sv_4560 v1 v2 v3
du_res'45'sv_4560 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
du_res'45'sv_4560 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe du_unit'45'storedvalue_3934
      MAlonzo.Code.Once.Res.C_returns_12 v3
        -> coe C_SV'45'Lit_74 (coe v0) (coe v1) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-out-aux
d_pure'45'sigop'45'out'45'aux_4580 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64
d_pure'45'sigop'45'out'45'aux_4580 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> coe
                    d_pure'45'sigop'45'out'45'val_4556 (coe v0) (coe v1) (coe v2)
                    (coe v3) (coe v7)
                    (coe du_readTyped_4074 (coe v1) (coe v8) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    d_pure'45'sigop'45'out'45'val_4556 (coe v0) (coe v1) (coe v2)
                    (coe v3) (coe v7)
                    (coe
                       du_readReg'45'typed_4008 (coe v1)
                       (coe du_readReg_172 (coe d_regs_940 (coe v4)) (coe C_Input1_56)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_structured'45'pure'45'sigop'45'output_4402 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-output-of
d_exec'45'sigop'45'output'45'of_4616 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> T_StoredValue_64
d_exec'45'sigop'45'output'45'of_4616 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             d_pure'45'sigop'45'output_4550 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe du_unit'45'storedvalue_3934
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe du_unit'45'storedvalue_3934
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             d_call'45'sigop'45'output_4538 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-events-of
d_sigop'45'events'45'of_4630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_sigop'45'events'45'of_4630 ~v0 v1 ~v2 v3 v4 v5
  = du_sigop'45'events'45'of_4630 v1 v3 v4 v5
du_sigop'45'events'45'of_4630 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_sigop'45'events'45'of_4630 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe du_machine'45'events_4446 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe du_machine'45'events_4446 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe du_machine'45'events_4446 (coe v0) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-events
d_sigop'45'events_4648 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_sigop'45'events_4648 ~v0 v1 ~v2 v3 v4
  = du_sigop'45'events_4648 v1 v3 v4
du_sigop'45'events_4648 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_sigop'45'events_4648 v0 v1 v2
  = coe
      du_sigop'45'events'45'of_4630 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-output
d_exec'45'sigop'45'output_4658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> T_StoredValue_64
d_exec'45'sigop'45'output_4658 v0 v1 v2 v3 v4
  = coe
      d_exec'45'sigop'45'output'45'of_4616 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v3)) (coe v3)
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.unread?
d_unread'63'_4666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> Maybe AgdaAny -> Bool
d_unread'63'_4666 ~v0 ~v1 v2 = du_unread'63'_4666 v2
du_unread'63'_4666 :: Maybe AgdaAny -> Bool
du_unread'63'_4666 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-faults-of
d_exec'45'sigop'45'faults'45'of_4672 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
d_exec'45'sigop'45'faults'45'of_4672 ~v0 v1 ~v2 v3 v4 v5
  = du_exec'45'sigop'45'faults'45'of_4672 v1 v3 v4 v5
du_exec'45'sigop'45'faults'45'of_4672 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
du_exec'45'sigop'45'faults'45'of_4672 v0 v1 v2 v3
  = coe
      seq (coe v1)
      (coe
         du_unread'63'_4666
         (coe
            du_decode'45'at_4410 (coe v0)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v2))
            (coe du_readReg_172 (coe d_regs_940 (coe v3)) (coe C_Input1_56))
            (coe v3)))
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-faults
d_exec'45'sigop'45'faults_4694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
d_exec'45'sigop'45'faults_4694 ~v0 v1 ~v2 v3 v4
  = du_exec'45'sigop'45'faults_4694 v1 v3 v4
du_exec'45'sigop'45'faults_4694 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
du_exec'45'sigop'45'faults_4694 v0 v1 v2
  = coe
      du_exec'45'sigop'45'faults'45'of_4672 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-halts-of
d_exec'45'sigop'45'halts'45'of_4704 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
d_exec'45'sigop'45'halts'45'of_4704 ~v0 v1 ~v2 v3 v4 v5
  = du_exec'45'sigop'45'halts'45'of_4704 v1 v3 v4 v5
du_exec'45'sigop'45'halts'45'of_4704 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
du_exec'45'sigop'45'halts'45'of_4704 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             du_exec'45'sigop'45'faults'45'of_4672 (coe v0) (coe v1) (coe v2)
             (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe
             du_exec'45'sigop'45'faults'45'of_4672 (coe v0)
             (coe MAlonzo.Code.Once.SigOp.Info.C_Emits_64) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             du_exec'45'sigop'45'faults'45'of_4672 (coe v0) (coe v1) (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-halts
d_exec'45'sigop'45'halts_4724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
d_exec'45'sigop'45'halts_4724 ~v0 v1 ~v2 v3 v4
  = du_exec'45'sigop'45'halts_4724 v1 v3 v4
du_exec'45'sigop'45'halts_4724 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
du_exec'45'sigop'45'halts_4724 v0 v1 v2
  = coe
      du_exec'45'sigop'45'halts'45'of_4704 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.res-just
d_res'45'just_4732 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> MAlonzo.Code.Once.Res.T_Res_6 -> Maybe AgdaAny
d_res'45'just_4732 ~v0 ~v1 v2 = du_res'45'just_4732 v2
du_res'45'just_4732 ::
  MAlonzo.Code.Once.Res.T_Res_6 -> Maybe AgdaAny
du_res'45'just_4732 v0
  = case coe v0 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.Res.C_returns_12 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-ans-at
d_call'45'ans'45'at_4742 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe AgdaAny -> Maybe AgdaAny
d_call'45'ans'45'at_4742 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> case coe v6 of
                           MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                             -> coe
                                  MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                                  (coe
                                     MAlonzo.Code.Once.IR.Semantics.Boundary.du_atTarget_62
                                     (coe
                                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_218
                                        (coe v0))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.IR.Semantics.Trace.d_answer_208
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_164
                                           (coe v0))
                                        (d_ev'45'log_948 (coe v4))
                                        (coe
                                           MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
                                           (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3))
                                           (coe v1)
                                           (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3))
                                           (coe v2))
                                        v9 v10))
                           MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v6
                           _ -> MAlonzo.RTE.mazUnreachableError
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe
                    seq (coe v8) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.pure-ans-at
d_pure'45'ans'45'at_4770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny -> Maybe AgdaAny
d_pure'45'ans'45'at_4770 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_res'45'just_4732
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_214 (coe v0)) v3
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_218
                   (coe v0))
                v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-answer-of
d_sigop'45'answer'45'of_4782 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Maybe AgdaAny
d_sigop'45'answer'45'of_4782 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             d_pure'45'ans'45'at_4770 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_decode'45'at_4410 (coe v1)
                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4))
                (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe C_Input1_56))
                (coe v5))
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             d_call'45'ans'45'at_4742 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
             (coe
                d_call'45'sigop'45'dec_4510 (coe v0) (coe v1) (coe v2) (coe v4))
             (coe
                du_decode'45'at_4410 (coe v1)
                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4))
                (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe C_Input1_56))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-answer
d_sigop'45'answer_4796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Maybe AgdaAny
d_sigop'45'answer_4796 v0 v1 v2 v3 v4
  = coe
      d_sigop'45'answer'45'of_4782 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v3)) (coe v3)
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-at
d_sigop'45'store'45'at_4804 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> T_LocState_920 -> T_LocState_920
d_sigop'45'store'45'at_4804 v0 v1 v2 v3 v4 v5
  = if coe v2
      then case coe v3 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                      -> coe
                           d_writeTyped_4128 (coe v0) (coe v1) (coe v7) (coe v6) (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v5
-- Once.CCC.Machine.SMCore.AbstractExec.arg-words
d_arg'45'words_4824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Integer
d_arg'45'words_4824 ~v0 v1 v2 = du_arg'45'words_4824 v1 v2
du_arg'45'words_4824 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Integer
du_arg'45'words_4824 v0 v1
  = let v2 = 0 :: Integer in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
                  -> coe du_tsize_4062 (coe v0)
                _ -> coe v2
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
                  -> coe du_tsize_4062 (coe v0)
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.ans-words
d_ans'45'words_4830 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
d_ans'45'words_4830 ~v0 v1 = du_ans'45'words_4830 v1
du_ans'45'words_4830 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
du_ans'45'words_4830 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_in'45'memory'63'_3694 (coe v0)) (coe du_tsize_4062 (coe v0))
      (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.ans-had
d_ans'45'had_4836 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> Bool
d_ans'45'had_4836 ~v0 ~v1 v2 v3 v4 = du_ans'45'had_4836 v2 v3 v4
du_ans'45'had_4836 ::
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> Bool
du_ans'45'had_4836 v0 v1 v2
  = if coe v0
      then case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> case coe v2 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4 -> coe v0
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                      -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v0
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
-- Once.CCC.Machine.SMCore.AbstractExec.ans-had-reg
d_ans'45'had'45'reg_4846 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ans'45'had'45'reg_4846 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.ans-had-just
d_ans'45'had'45'just_4856 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ans'45'had'45'just_4856 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-regs-ok
d_sigop'45'regs'45'ok_4858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LocState_920 -> Bool
d_sigop'45'regs'45'ok_4858 ~v0 v1 v2
  = du_sigop'45'regs'45'ok_4858 v1 v2
du_sigop'45'regs'45'ok_4858 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LocState_920 -> Bool
du_sigop'45'regs'45'ok_4858 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_reg'45'ok_202 (coe d_regs_940 (coe v1)) (coe C_Input1_56))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe d_in'45'memory'63'_3694 (coe v0)))
         (coe du_reg'45'ok_202 (coe d_regs_940 (coe v1)) (coe C_Output_58)))
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-gate
d_sigop'45'gate_4868 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> Bool
d_sigop'45'gate_4868 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_sigop'45'regs'45'ok_4858 (coe v2) (coe v5))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_range'45'ok_2608 (coe v0)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe d_current'45'frame_1374 (coe v3))
                  (coe d_frame'45'slots_1378 (coe v3)))
               (coe d_saved'45'frames_1376 (coe v3)))
            (coe
               du_arg'45'words_4824 (coe v1)
               (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4)))
            (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe C_Input1_56)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               d_ans'45'ok_2636 (coe v0)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe d_current'45'frame_1374 (coe v3))
                     (coe d_frame'45'slots_1378 (coe v3)))
                  (coe d_saved'45'frames_1376 (coe v3)))
               (coe du_ans'45'words_4830 (coe v2))
               (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe C_Output_58)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                  (coe
                     MAlonzo.Code.Data.Bool.Base.d_not_22
                     (coe d_in'45'memory'63'_3694 (coe v2)))
                  (coe
                     d_after'45'arg_2670 (coe v0)
                     (coe
                        du_arg'45'words_4824 (coe v1)
                        (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4)))
                     (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe C_Input1_56))
                     (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe C_Output_58))))
               (coe
                  du_ans'45'had_4836 (coe d_in'45'memory'63'_3694 (coe v2))
                  (coe
                     du_sv'45'as'45'loc_2210
                     (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe C_Output_58)))
                  (coe
                     d_sigop'45'answer_4796 (coe v0) (coe v1) (coe v2) (coe v4)
                     (coe v5))))))
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store
d_sigop'45'store_4884 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> T_LocState_920
d_sigop'45'store_4884 v0 v1 v2 v3 v4
  = coe
      d_sigop'45'store'45'at_4804 (coe v0) (coe v2)
      (coe d_in'45'memory'63'_3694 (coe v2))
      (coe
         du_sv'45'as'45'loc_2210
         (coe du_readReg_172 (coe d_regs_940 (coe v4)) (coe C_Output_58)))
      (coe
         d_sigop'45'answer_4796 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe v4))
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-keeps
d_sigop'45'store'45'keeps_4908 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 -> ()) ->
  (T_LocState_920 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4182 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> AgdaAny -> AgdaAny
d_sigop'45'store'45'keeps_4908 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_sigop'45'store'45'keeps_4908 v0 v2 v3 v4 v5 v6 v7
du_sigop'45'store'45'keeps_4908 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4182 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 -> AgdaAny -> AgdaAny
du_sigop'45'store'45'keeps_4908 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_go_4932 (coe v0) (coe v1) (coe v3) (coe v5) (coe v6)
      (coe d_in'45'memory'63'_3694 (coe v3))
      (coe
         du_sv'45'as'45'loc_2210
         (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe C_Output_58)))
      (coe
         d_sigop'45'answer_4796 (coe v0) (coe v2) (coe v3) (coe v4)
         (coe v5))
-- Once.CCC.Machine.SMCore.AbstractExec._.go
d_go_4932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 -> ()) ->
  (T_LocState_920 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4182 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  AgdaAny ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> AgdaAny
d_go_4932 v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_go_4932 v0 v2 v4 v6 v7 v8 v9 v10
du_go_4932 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4182 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LocState_920 ->
  AgdaAny ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> AgdaAny
du_go_4932 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v5
      then case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
                      -> coe
                           du_writeTyped'45'keeps_4250 (coe v0) (coe v1) (coe v2) (coe v9)
                           (coe v8) (coe v3) (coe v4)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v4
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-id
d_sigop'45'store'45'id_4948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'store'45'id_4948 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.go
d_go_4964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_920 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_4964 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.lit-value
d_lit'45'value_4970 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 -> AgdaAny -> AgdaAny
d_lit'45'value_4970 v0 ~v1 v2 v3 = du_lit'45'value_4970 v0 v2 v3
du_lit'45'value_4970 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 -> AgdaAny -> AgdaAny
du_lit'45'value_4970 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.Type.C_fits'45'int_26
        -> coe
             MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
             (coe
                mulInt (coe (8 :: Integer))
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_frame'45'word_132 (coe v0)))
             (coe v2)
      MAlonzo.Code.Once.Type.C_fits'45'float_28
        -> coe
             MAlonzo.Code.Once.Float.Word.d_round_58
             (coe
                MAlonzo.Code.Once.CCC.FrameSemantics.d_float'45'format_162
                (coe v0))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.heapRefOf
d_heapRefOf_4976 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Maybe Integer
d_heapRefOf_4976 ~v0 v1 = du_heapRefOf_4976 v1
du_heapRefOf_4976 :: T_StoredValue_64 -> Maybe Integer
du_heapRefOf_4976 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         C_SV'45'Ptr_68 v2
           -> case coe v2 of
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v3
                  -> coe
                       MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                       (coe
                          MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                          (coe
                             MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v3)))
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeAtMem
d_freeAtMem_4980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_freeAtMem_4980 ~v0 v1 v2 = du_freeAtMem_4980 v1 v2
du_freeAtMem_4980 ::
  Maybe Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_freeAtMem_4980 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_clearBlock_1634 (coe v1) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeAtMark
d_freeAtMark_4988 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> (Integer -> Bool) -> Integer -> Bool
d_freeAtMark_4988 ~v0 v1 v2 v3 = du_freeAtMark_4988 v1 v2 v3
du_freeAtMark_4988 ::
  Maybe Integer -> (Integer -> Bool) -> Integer -> Bool
du_freeAtMark_4988 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe eqInt (coe v2) (coe v3)) (coe v1 v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem
d_freeMem_5000 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_freeMem_5000 ~v0 v1 v2 = du_freeMem_5000 v1 v2
du_freeMem_5000 ::
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_freeMem_5000 v0 v1
  = coe du_freeAtMem_4980 (coe du_heapRefOf_4976 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeMark
d_freeMark_5006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> (Integer -> Bool) -> Integer -> Bool
d_freeMark_5006 ~v0 v1 v2 = du_freeMark_5006 v1 v2
du_freeMark_5006 ::
  T_StoredValue_64 -> (Integer -> Bool) -> Integer -> Bool
du_freeMark_5006 v0 v1
  = coe du_freeAtMark_4988 (coe du_heapRefOf_4976 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-keeps
d_freeMem'45'keeps_5020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_freeMem'45'keeps_5020 ~v0 ~v1 v2 ~v3 v4 v5 v6
  = du_freeMem'45'keeps_5020 v2 v4 v5 v6
du_freeMem'45'keeps_5020 ::
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> AgdaAny
du_freeMem'45'keeps_5020 v0 v1 v2 v3
  = coe
      du_at_5048 (coe v1) (coe v2) (coe v3)
      (coe du_heapRefOf_4976 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.clear
d_clear_5044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> AgdaAny
d_clear_5044 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9
  = du_clear_5044 v5 v6 v9
du_clear_5044 ::
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> AgdaAny
du_clear_5044 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe seq (coe v4) (coe v0)
             else coe seq (coe v4) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> Maybe Integer -> AgdaAny
d_at_5048 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 = du_at_5048 v4 v5 v6 v7
du_at_5048 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> Maybe Integer -> AgdaAny
du_at_5048 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             du_clear_5044 (coe v1) (coe v2)
             (coe
                MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
                (coe
                   MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                   (coe
                      MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v0)))
                (coe v4))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-just
d_freeMem'45'just_5060 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'just_5060 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.clear-no
d_clear'45'no_5082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'no_5082 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.≡ᵇ-false
d_'8801''7495''45'false_5092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'8801''7495''45'false_5092 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.∨-false
d_'8744''45'false_5104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'false_5104 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-miss
d_freeMem'45'miss_5114 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'miss_5114 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-unmarked
d_freeMem'45'unmarked_5134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'unmarked_5134 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_5152 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMark-mono
d_freeMark'45'mono_5164 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMark'45'mono_5164 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.∨-true
d_'8744''45'true_5182 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'true_5182 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_5188 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeBlock
d_freeBlock_5192 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_freeBlock_5192 ~v0 v1 v2 v3 = du_freeBlock_5192 v1 v2 v3
du_freeBlock_5192 ::
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_freeBlock_5192 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         C_mkLocState_956 (coe d_regs_940 (coe v1))
         (coe d_stackMem_942 (coe v1))
         (coe du_freeMem_5000 (coe v0) (coe d_heapMem_944 (coe v1)))
         (coe d_halted_946 (coe v1)) (coe d_ev'45'log_948 (coe v1))
         (coe d_left_950 (coe v1)) (coe d_faulted_952 (coe v1))
         (coe d_rdead_954 (coe v1)))
      (coe
         C_mkAllocState_1388 (coe d_current'45'frame_1374 (coe v2))
         (coe d_saved'45'frames_1376 (coe v2))
         (coe d_frame'45'slots_1378 (coe v2))
         (coe d_next'45'slot_1380 (coe v2))
         (coe d_next'45'heap'45'ref_1382 (coe v2))
         (coe d_block'45'size_1384 (coe v2))
         (coe du_freeMark_5006 (coe v0) (coe d_freed_1386 (coe v2))))
-- Once.CCC.Machine.SMCore.AbstractExec.baseAt
d_baseAt_5200 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_StoredValue_64 ->
  (Integer -> Integer) -> (Integer -> Bool) -> Bool
d_baseAt_5200 ~v0 v1 v2 v3 v4 = du_baseAt_5200 v1 v2 v3 v4
du_baseAt_5200 ::
  Integer ->
  T_StoredValue_64 ->
  (Integer -> Integer) -> (Integer -> Bool) -> Bool
du_baseAt_5200 v0 v1 v2 v3
  = let v4 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v1 of
         C_SV'45'Ptr_68 v5
           -> case coe v5 of
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v6
                  -> coe
                       MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                       (coe
                          eqInt
                          (coe
                             MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'offset_46 (coe v6))
                          (coe (0 :: Integer)))
                       (coe
                          MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                          (coe
                             eqInt
                             (coe
                                v2
                                (MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                                   (coe
                                      MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44
                                      (coe v6))))
                             (coe v0))
                          (coe
                             MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                             (coe ltInt (coe (0 :: Integer)) (coe v0))
                             (coe
                                MAlonzo.Code.Data.Bool.Base.d_not_22
                                (coe
                                   v3
                                   (MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
                                      (coe
                                         MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44
                                         (coe v6)))))))
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.baseOk
d_baseOk_5216 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_AllocState_1248 -> Bool
d_baseOk_5216 ~v0 v1 v2 v3 = du_baseOk_5216 v1 v2 v3
du_baseOk_5216 ::
  Integer -> T_StoredValue_64 -> T_AllocState_1248 -> Bool
du_baseOk_5216 v0 v1 v2
  = coe
      du_baseAt_5200 (coe v0) (coe v1)
      (coe d_block'45'size_1384 (coe v2)) (coe d_freed_1386 (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.baseOk-alloc
d_baseOk'45'alloc_5232 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_StoredValue_64 ->
  T_AllocState_1248 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_baseOk'45'alloc_5232 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.sameBlock
d_sameBlock_5248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> Maybe Integer -> Bool
d_sameBlock_5248 ~v0 v1 v2 = du_sameBlock_5248 v1 v2
du_sameBlock_5248 :: Maybe Integer -> Maybe Integer -> Bool
du_sameBlock_5248 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v1 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
               -> coe eqInt (coe v2) (coe v3)
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.linkOf
d_linkOf_5256 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_LocState_920 -> Maybe T_StoredValue_64
d_linkOf_5256 ~v0 v1 v2 = du_linkOf_5256 v1 v2
du_linkOf_5256 ::
  T_StoredValue_64 -> T_LocState_920 -> Maybe T_StoredValue_64
du_linkOf_5256 v0 v1
  = coe
      du_linkAt_5266 (coe v1) (coe du_sv'45'as'45'loc_2210 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.linkAt
d_linkAt_5266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_linkAt_5266 ~v0 ~v1 v2 v3 = du_linkAt_5266 v2 v3
du_linkAt_5266 ::
  T_LocState_920 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_linkAt_5266 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             du_readLoc_1462 (coe v0)
             (coe du_offsetLoc_90 (coe v2) (coe d_free'45'link_3524))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.chainFault
d_chainFault_5270 ::
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainFault_5270 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         C_mkLocState_956 (coe d_regs_940 (coe v0))
         (coe d_stackMem_942 (coe v0)) (coe d_heapMem_944 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe d_ev'45'log_948 (coe v0)) (coe d_left_950 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe d_rdead_954 (coe v0)))
      (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.chainFree
d_chainFree_5276 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainFree_5276 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_956 (coe d_regs_940 (coe v5))
                (coe d_stackMem_942 (coe v5)) (coe d_heapMem_944 (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_ev'45'log_948 (coe v5)) (coe d_left_950 (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_rdead_954 (coe v5)))
             (coe v6)
      _ -> let v7 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_chainStep_5278 (coe v0) (coe v1) (coe v7) (coe v3) (coe v4)
                (coe du_baseOk_5216 (coe v1) (coe v3) (coe v6))
                (coe
                   du_sameBlock_5248 (coe du_heapRefOf_4976 (coe v3))
                   (coe du_heapRefOf_4976 (coe v4)))
                (coe du_linkOf_5256 (coe v3) (coe v5)) (coe v5) (coe v6))
-- Once.CCC.Machine.SMCore.AbstractExec.chainStep
d_chainStep_5278 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainStep_5278 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = if coe v5
      then if coe v6
             then coe du_freeBlock_5192 (coe v3) (coe v8) (coe v9)
             else (case coe v7 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                       -> coe
                            d_chainOn_5280 (coe v0) (coe v1) (coe v2) (coe v10) (coe v4)
                            (coe du_freeBlock_5192 (coe v3) (coe v8) (coe v9))
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe
                               C_mkLocState_956 (coe d_regs_940 (coe v8))
                               (coe d_stackMem_942 (coe v8)) (coe d_heapMem_944 (coe v8)) (coe v5)
                               (coe d_ev'45'log_948 (coe v8)) (coe d_left_950 (coe v8)) (coe v5)
                               (coe d_rdead_954 (coe v8)))
                            (coe v9)
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_956 (coe d_regs_940 (coe v8))
                (coe d_stackMem_942 (coe v8)) (coe d_heapMem_944 (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_ev'45'log_948 (coe v8)) (coe d_left_950 (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_rdead_954 (coe v8)))
             (coe v9)
-- Once.CCC.Machine.SMCore.AbstractExec.chainOn
d_chainOn_5280 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainOn_5280 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             d_chainFree_5276 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v6) (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.chain-alloc
d_chain'45'alloc_5386 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chain'45'alloc_5386 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_freed_1386 (coe v6)) erased
      _ -> let v7 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_step'45'alloc_5408 (coe v0) (coe v1) (coe v7) (coe v3) (coe v4)
                (coe du_baseOk_5216 (coe v1) (coe v3) (coe v6))
                (coe
                   du_sameBlock_5248 (coe du_heapRefOf_4976 (coe v3))
                   (coe du_heapRefOf_4976 (coe v4)))
                (coe du_linkOf_5256 (coe v3) (coe v5)) (coe v5) (coe v6))
-- Once.CCC.Machine.SMCore.AbstractExec.step-alloc
d_step'45'alloc_5408 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step'45'alloc_5408 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = if coe v5
      then if coe v6
             then coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_freeMark_5006 (coe v3) (coe d_freed_1386 (coe v9))) erased
             else (case coe v7 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                       -> coe
                            d_chain'45'alloc_5386 (coe v0) (coe v1) (coe v2) (coe v10) (coe v4)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe du_freeBlock_5192 (coe v3) (coe v8) (coe v9)))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_freeBlock_5192 (coe v3) (coe v8) (coe v9)))
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe d_freed_1386 (coe v9)) erased
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_freed_1386 (coe v9)) erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-ind
d_chain'45'ind_5512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 -> T_AllocState_1248 -> ()) ->
  (T_StoredValue_64 ->
   T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny) ->
  (T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny
d_chain'45'ind_5512 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = du_chain'45'ind_5512 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10
du_chain'45'ind_5512 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_StoredValue_64 ->
   T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny) ->
  (T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny
du_chain'45'ind_5512 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v4 of
      0 -> coe v2 v7 v8 v9
      _ -> let v10 = subInt (coe v4) (coe (1 :: Integer)) in
           coe
             (coe
                du_step'45'ind_5544 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                (coe v5) (coe v6) (coe du_baseOk_5216 (coe v3) (coe v5) (coe v8))
                (coe
                   du_sameBlock_5248 (coe du_heapRefOf_4976 (coe v5))
                   (coe du_heapRefOf_4976 (coe v6)))
                (coe du_linkOf_5256 (coe v5) (coe v7)) (coe v7) (coe v8) (coe v9))
-- Once.CCC.Machine.SMCore.AbstractExec.step-ind
d_step'45'ind_5544 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 -> T_AllocState_1248 -> ()) ->
  (T_StoredValue_64 ->
   T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny) ->
  (T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny
d_step'45'ind_5544 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_step'45'ind_5544 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_step'45'ind_5544 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_StoredValue_64 ->
   T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny) ->
  (T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 -> T_AllocState_1248 -> AgdaAny -> AgdaAny
du_step'45'ind_5544 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = if coe v7
      then if coe v8
             then coe v1 v5 v10 v11 v12
             else (case coe v9 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                       -> coe
                            du_chain'45'ind_5512 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                            (coe v13) (coe v6)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe du_freeBlock_5192 (coe v5) (coe v10) (coe v11)))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_freeBlock_5192 (coe v5) (coe v10) (coe v11)))
                            (coe v1 v5 v10 v11 v12)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2 v10 v11 v12
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe v2 v10 v11 v12
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks
d_KeepsMarks_5674 a0 a1 = ()
data T_KeepsMarks_5674 = C_constructor_5706
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-upd
d_km'45'upd_5696 ::
  T_KeepsMarks_5674 ->
  T_AllocState_1248 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'upd_5696 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-fr
d_km'45'fr_5700 ::
  T_KeepsMarks_5674 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'fr_5700 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-size
d_km'45'size_5704 ::
  T_KeepsMarks_5674 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'size_5704 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.km-free
d_km'45'free_5716 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_AllocState_1248 -> T_AllocState_1248) ->
  T_KeepsMarks_5674 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'free_5716 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-state
d_chain'45'state_5744 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  (T_AllocState_1248 -> T_AllocState_1248) ->
  T_KeepsMarks_5674 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'state_5744 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-state
d_step'45'state_5766 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  (T_AllocState_1248 -> T_AllocState_1248) ->
  T_KeepsMarks_5674 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'state_5766 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-keeps
d_chain'45'keeps_5888 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (T_LocState_920 -> AgdaAny) ->
  (T_LocState_920 ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe T_StoredValue_64) ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (T_LocState_920 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'keeps_5888 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-keeps
d_step'45'keeps_5918 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (T_LocState_920 -> AgdaAny) ->
  (T_LocState_920 ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe T_StoredValue_64) ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (T_LocState_920 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'keeps_5918 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-flt
d_chain'45'flt_6046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'flt_6046 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-flt
d_step'45'flt_6066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'flt_6066 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-heap
d_chain'45'heap_6168 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'heap_6168 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-halt
d_chain'45'halt_6220 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'halt_6220 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.out
d_out_6240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out_6240 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._._.t≢f
d_t'8802'f_6250 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'f_6250 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-alloc-upd
d_chain'45'alloc'45'upd_6284 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  (T_AllocState_1248 -> T_AllocState_1248) ->
  T_KeepsMarks_5674 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'alloc'45'upd_6284 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-alloc-upd
d_step'45'alloc'45'upd_6306 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  (T_AllocState_1248 -> T_AllocState_1248) ->
  T_KeepsMarks_5674 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'alloc'45'upd_6306 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.reg-in
d_reg'45'in_6406 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> Bool
d_reg'45'in_6406 v0 v1 = coe d_regIn_1086 (coe v0) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.reg-rd
d_reg'45'rd_6410 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 -> T_AbstractReg_54 -> Bool
d_reg'45'rd_6410 v0 v1 v2
  = coe d_regRd_1098 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.place-rd
d_place'45'rd_6416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Place_3468 -> T_LocState_920 -> Bool
d_place'45'rd_6416 v0 v1 v2
  = case coe v1 of
      C_p'45'slot_3470 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_p'45'at_3472 v3 v4
        -> coe d_reg'45'rd_6410 (coe v0) (coe v2) (coe v3)
      C_p'45'rec_3474 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.src-rd
d_src'45'rd_6426 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3476 -> T_LocState_920 -> Bool
d_src'45'rd_6426 v0 v1 v2
  = case coe v1 of
      C_s'45'reg_3478 v3
        -> coe d_reg'45'rd_6410 (coe v0) (coe v2) (coe v3)
      C_s'45'word_3480 v3
        -> coe d_place'45'rd_6416 (coe v0) (coe v3) (coe v2)
      C_s'45'addr'45'slot_3482 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'addr'45'at_3484 v3 v4
        -> coe d_reg'45'rd_6410 (coe v0) (coe v2) (coe v3)
      C_s'45'tag_3486 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'const_3492 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'code_3494 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.mv-rd
d_mv'45'rd_6448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 -> T_AbstractReg_54 -> T_AbstractReg_54 -> Bool
d_mv'45'rd_6448 v0 v1 v2 v3
  = let v4 = d_reg'45'rd_6410 (coe v0) (coe v1) (coe v2) in
    coe
      (case coe v2 of
         C_Input1_56
           -> case coe v3 of
                C_Output_58 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         C_Output_58
           -> case coe v3 of
                C_Input1_56 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.src-rd-to
d_src'45'rd'45'to_6460 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3476 -> T_AbstractReg_54 -> T_LocState_920 -> Bool
d_src'45'rd'45'to_6460 v0 v1 v2 v3
  = let v4 = d_src'45'rd_6426 (coe v0) (coe v1) (coe v3) in
    coe
      (case coe v1 of
         C_s'45'reg_3478 v5
           -> coe d_mv'45'rd_6448 (coe v0) (coe v3) (coe v5) (coe v2)
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.load-ok?
d_load'45'ok'63'_6474 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3476 -> T_AbstractReg_54 -> T_LocState_920 -> Bool
d_load'45'ok'63'_6474 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_src'45'rd'45'to_6460 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe d_reg'45'in_6406 (coe v0) (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.st-rd
d_st'45'rd_6482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_920 -> T_AbstractReg_54 -> T_Place_3468 -> Bool
d_st'45'rd_6482 v0 v1 v2 v3
  = case coe v3 of
      C_p'45'slot_3470 v4
        -> coe d_reg'45'rd_6410 (coe v0) (coe v1) (coe v2)
      C_p'45'at_3472 v4 v5
        -> coe d_reg'45'rd_6410 (coe v0) (coe v1) (coe v2)
      C_p'45'rec_3474 v4 -> coe d_reg'45'in_6406 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.store-ok?
d_store'45'ok'63'_6496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> T_Place_3468 -> T_LocState_920 -> Bool
d_store'45'ok'63'_6496 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_st'45'rd_6482 (coe v0) (coe v3) (coe v1) (coe v2))
      (coe d_place'45'rd_6416 (coe v0) (coe v2) (coe v3))
-- Once.CCC.Machine.SMCore.AbstractExec.reg-guard
d_reg'45'guard_6504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> T_LocState_920 -> T_LocState_920 -> T_LocState_920
d_reg'45'guard_6504 ~v0 v1 = du_reg'45'guard_6504 v1
du_reg'45'guard_6504 ::
  Bool -> T_LocState_920 -> T_LocState_920 -> T_LocState_920
du_reg'45'guard_6504 v0
  = if coe v0
      then coe (\ v1 v2 -> v2)
      else coe
             (\ v1 v2 ->
                coe
                  C_mkLocState_956 (coe d_regs_940 (coe v1))
                  (coe d_stackMem_942 (coe v1)) (coe d_heapMem_944 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_948 (coe v1)) (coe d_left_950 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_954 (coe v1)))
-- Once.CCC.Machine.SMCore.AbstractExec.load-src
d_load'45'src_6514 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3476 ->
  T_AbstractReg_54 ->
  T_LocState_920 -> T_AllocState_1248 -> T_LocState_920
d_load'45'src_6514 v0 v1
  = case coe v1 of
      C_s'45'reg_3478 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_956
                  (coe du_mv'45'reg_370 (coe d_regs_940 (coe v4)) (coe v2) (coe v3))
                  (coe d_stackMem_942 (coe v4)) (coe d_heapMem_944 (coe v4))
                  (coe d_halted_946 (coe v4)) (coe d_ev'45'log_948 (coe v4))
                  (coe d_left_950 (coe v4)) (coe d_faulted_952 (coe v4))
                  (coe d_rdead_954 (coe v4)))
      C_s'45'word_3480 v2
        -> case coe v2 of
             C_p'45'slot_3470 v3
               -> coe
                    (\ v4 v5 v6 ->
                       coe
                         du_exec'45'load'45'with'45'value_2322 v4
                         (coe
                            du_readLoc_1462 (coe v5)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                               (coe d_current'45'frame_1374 (coe v6)) (coe v3)))
                         v5)
             C_p'45'at_3472 v3 v4
               -> coe
                    (\ v5 v6 v7 ->
                       coe
                         du_exec'45'load'45'at'45'resolved_2418 v4 v5
                         (d_frame'45'gate_2542
                            (coe v0) (coe v7) (coe v4)
                            (coe
                               du_sv'45'as'45'loc_2210
                               (coe du_readReg_172 (coe d_regs_940 (coe v6)) (coe v3))))
                         v6)
             C_p'45'rec_3474 v3
               -> coe
                    (\ v4 v5 v6 ->
                       coe
                         du_rec'45'load_2364 v4 v3
                         (coe du_rec'45'gate_2536 (coe v6) (coe v3)) v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_s'45'addr'45'slot_3482 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_956
                  (coe
                     du_writeReg_184 (d_regs_940 (coe v4)) v3
                     (coe
                        C_SV'45'Ptr_68
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                           (coe d_current'45'frame_1374 (coe v5)) (coe v2))))
                  (coe d_stackMem_942 (coe v4)) (coe d_heapMem_944 (coe v4))
                  (coe d_halted_946 (coe v4)) (coe d_ev'45'log_948 (coe v4))
                  (coe d_left_950 (coe v4)) (coe d_faulted_952 (coe v4))
                  (coe d_rdead_954 (coe v4)))
      C_s'45'addr'45'at_3484 v2 v3
        -> coe
             (\ v4 v5 v6 ->
                coe
                  du_exec'45'addr'45'at'45'resolved_2482 v4
                  (d_block'45'size_1384 (coe v6)) v3
                  (coe
                     du_heap'45'gate_2562
                     (coe
                        du_sv'45'as'45'loc_2210
                        (coe du_readReg_172 (coe d_regs_940 (coe v5)) (coe v2))))
                  v5)
      C_s'45'tag_3486 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_956
                  (coe
                     du_writeReg_184 (d_regs_940 (coe v4)) v3
                     (coe C_SV'45'Tag_70 (coe v2)))
                  (coe d_stackMem_942 (coe v4)) (coe d_heapMem_944 (coe v4))
                  (coe d_halted_946 (coe v4)) (coe d_ev'45'log_948 (coe v4))
                  (coe d_left_950 (coe v4)) (coe d_faulted_952 (coe v4))
                  (coe d_rdead_954 (coe v4)))
      C_s'45'const_3492 v2 v3 v4
        -> coe
             (\ v5 v6 v7 ->
                coe
                  C_mkLocState_956
                  (coe
                     du_writeReg_184 (d_regs_940 (coe v6)) v5
                     (coe
                        C_SV'45'Lit_74 (coe v2) (coe v3)
                        (coe du_lit'45'value_4970 (coe v0) (coe v3) (coe v4))))
                  (coe d_stackMem_942 (coe v6)) (coe d_heapMem_944 (coe v6))
                  (coe d_halted_946 (coe v6)) (coe d_ev'45'log_948 (coe v6))
                  (coe d_left_950 (coe v6)) (coe d_faulted_952 (coe v6))
                  (coe d_rdead_954 (coe v6)))
      C_s'45'code_3494 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_956
                  (coe
                     du_writeReg_184 (d_regs_940 (coe v4)) v3
                     (coe C_SV'45'Code_76 (coe v2)))
                  (coe d_stackMem_942 (coe v4)) (coe d_heapMem_944 (coe v4))
                  (coe d_halted_946 (coe v4)) (coe d_ev'45'log_948 (coe v4))
                  (coe d_left_950 (coe v4)) (coe d_faulted_952 (coe v4))
                  (coe d_rdead_954 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.store-place
d_store'45'place_6594 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_Place_3468 ->
  T_LocState_920 -> T_AllocState_1248 -> T_LocState_920
d_store'45'place_6594 v0 v1 v2 v3 v4
  = case coe v2 of
      C_p'45'slot_3470 v5
        -> coe
             d_writeLoc_1660 (coe v0) (coe v3)
             (coe
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                (coe d_current'45'frame_1374 (coe v4)) (coe v5))
             (coe du_readReg_172 (coe d_regs_940 (coe v3)) (coe v1))
      C_p'45'at_3472 v5 v6
        -> coe
             d_exec'45'store'45'at'45'resolved_2452 v0
             (\ v7 ->
                coe
                  MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                  (coe d_freed_1386 v4 v7) (coe (0 :: Integer))
                  (coe d_block'45'size_1384 v4 v7))
             v6
             (d_frame'45'gate_2542
                (coe v0) (coe v4) (coe v6)
                (coe
                   du_sv'45'as'45'loc_2210
                   (coe du_readReg_172 (coe d_regs_940 (coe v3)) (coe v5))))
             (coe du_readReg_172 (coe d_regs_940 (coe v3)) (coe v1)) v3
      C_p'45'rec_3474 v5
        -> coe
             d_rec'45'store_2406 (coe v0) (coe v5)
             (coe du_rec'45'gate_2536 (coe v4) (coe v5))
             (coe du_reg'45'ok_202 (coe d_regs_940 (coe v3)) (coe v1))
             (coe du_readReg_172 (coe d_regs_940 (coe v3)) (coe v1)) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-abstract
d_exec'45'abstract_6622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3496 ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_6622 v0 v1 v2 v3
  = case coe v1 of
      C_instr'45'load_3498 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_reg'45'guard_6504
                (d_load'45'ok'63'_6474 (coe v0) (coe v4) (coe v5) (coe v2)) v2
                (coe d_load'45'src_6514 v0 v4 v5 v2 v3))
             (coe v3)
      C_instr'45'store_3500 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_reg'45'guard_6504
                (d_store'45'ok'63'_6496 (coe v0) (coe v4) (coe v5) (coe v2)) v2
                (d_store'45'place_6594
                   (coe v0) (coe v4) (coe v5) (coe v2) (coe v3)))
             (coe v3)
      C_instr'45'call'45'closure_3502
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'sigop_3508 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_956
                (coe
                   du_sigop'45'regs_286 (coe v0) (coe v5) (coe v6)
                   (coe d_out'45'ok_154 (coe d_regs_940 (coe v2)))
                   (coe
                      du_writeReg_184 (d_regs_940 (coe v2)) (coe C_Output_58)
                      (d_exec'45'sigop'45'output_4658
                         (coe v0) (coe v4) (coe v5) (coe v6) (coe v2))))
                (coe
                   d_stackMem_942
                   (coe
                      d_sigop'45'store_4884 (coe v0) (coe v4) (coe v5) (coe v6)
                      (coe v2)))
                (coe
                   d_heapMem_944
                   (coe
                      d_sigop'45'store_4884 (coe v0) (coe v4) (coe v5) (coe v6)
                      (coe v2)))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe du_exec'45'sigop'45'halts_4724 (coe v4) (coe v6) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         d_sigop'45'gate_4868 (coe v0) (coe v4) (coe v5) (coe v3) (coe v6)
                         (coe v2))))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe d_ev'45'log_948 (coe v2))
                   (coe du_sigop'45'events_4648 (coe v4) (coe v6) (coe v2)))
                (coe d_left_950 (coe v2))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe du_exec'45'sigop'45'faults_4694 (coe v4) (coe v6) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe
                            d_sigop'45'gate_4868 (coe v0) (coe v4) (coe v5) (coe v3) (coe v6)
                            (coe v2)))
                      (coe d_faulted_952 (coe v2))))
                (coe d_rdead_954 (coe v2)))
             (coe v3)
      C_instr'45'save'45'closure'45'reg_3510
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'alloc'45'heap_3512 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_956
                (coe
                   du_writeReg_184 (d_regs_940 (coe v2)) (coe C_Output_58)
                   (coe
                      C_SV'45'Ptr_68
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                            (coe
                               MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                               (coe d_next'45'heap'45'ref_1382 (coe v3)))))))
                (coe d_stackMem_942 (coe v2)) (coe d_heapMem_944 (coe v2))
                (coe d_halted_946 (coe v2)) (coe d_ev'45'log_948 (coe v2))
                (coe d_left_950 (coe v2)) (coe d_faulted_952 (coe v2))
                (coe d_rdead_954 (coe v2)))
             (coe
                C_mkAllocState_1388 (coe d_current'45'frame_1374 (coe v3))
                (coe d_saved'45'frames_1376 (coe v3))
                (coe d_frame'45'slots_1378 (coe v3))
                (coe d_next'45'slot_1380 (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                         (coe d_next'45'heap'45'ref_1382 (coe v3)))))
                (coe
                   d_size'45'with_1236 (coe v4)
                   (coe d_next'45'heap'45'ref_1382 (coe v3))
                   (coe d_block'45'size_1384 (coe v3)))
                (coe d_freed_1386 (coe v3)))
      C_instr'45'reg'45'op_3514 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_exec'45'reg'45'op_1202 (coe v0) (coe v4) (coe v2)) (coe v3)
      C_instr'45'ctrl_3516 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'free'45'heap_3518 v4
        -> coe
             du_freeBlock_5192
             (coe du_readReg_172 (coe d_regs_940 (coe v2)) (coe C_Input1_56))
             (coe v2) (coe v3)
      C_instr'45'room_3520 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'free'45'chain_3522 v4
        -> coe
             d_chainFree_5276 (coe v0) (coe v4)
             (coe d_next'45'heap'45'ref_1382 (coe v3))
             (coe du_readReg_172 (coe d_regs_940 (coe v2)) (coe C_Output_58))
             (coe du_readReg_172 (coe d_regs_940 (coe v2)) (coe C_Input1_56))
             (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace
d_exec'45'trace_6624 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_AbstractInstr_3496] ->
  T_LocState_920 ->
  T_AllocState_1248 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'trace_6624 v0 v1 v2 v3
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> let v6 = d_halted_946 (coe v2) in
           coe
             (if coe v6
                then coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
                else coe
                       d_exec'45'trace_6624 (coe v0) (coe v5)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe d_exec'45'abstract_6622 (coe v0) (coe v4) (coe v2) (coe v3)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe d_exec'45'abstract_6622 (coe v0) (coe v4) (coe v2) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.load-pass
d_load'45'pass_6740 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3476 ->
  T_AbstractReg_54 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'pass_6740 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.store-pass
d_store'45'pass_6762 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_Place_3468 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'pass_6762 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-true
d_guard'45'true_6782 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_LocState_920 ->
  T_LocState_920 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'true_6782 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-fault
d_guard'45'fault_6798 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_LocState_920 ->
  T_LocState_920 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'fault_6798 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-keeps
d_guard'45'keeps_6818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_920 -> ()) ->
  Bool ->
  T_LocState_920 -> T_LocState_920 -> AgdaAny -> AgdaAny -> AgdaAny
d_guard'45'keeps_6818 ~v0 ~v1 v2 ~v3 ~v4 v5 v6
  = du_guard'45'keeps_6818 v2 v5 v6
du_guard'45'keeps_6818 :: Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_guard'45'keeps_6818 v0 v1 v2 = if coe v0 then coe v2 else coe v1
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace-cons
d_exec'45'trace'45'cons_6852 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3496 ->
  [T_AbstractInstr_3496] ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'cons_6852 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace-single
d_exec'45'trace'45'single_6898 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3496 ->
  T_LocState_920 ->
  T_AllocState_1248 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'single_6898 = erased
