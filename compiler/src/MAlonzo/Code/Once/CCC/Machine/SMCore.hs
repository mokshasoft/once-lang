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
import qualified MAlonzo.Code.Once.Arith.Machine.IR
import qualified MAlonzo.Code.Once.Arith.Type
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
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'sclob_146 (coe v0))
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
-- Once.CCC.Machine.SMCore.dropScratch
d_dropScratch_452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> T_Registers_128 -> T_Registers_128
d_dropScratch_452 ~v0 v1 v2 = du_dropScratch_452 v1 v2
du_dropScratch_452 ::
  T_AbstractReg_54 -> T_Registers_128 -> T_Registers_128
du_dropScratch_452 v0 v1
  = case coe v0 of
      C_Input1_56 -> coe du_drop'45'bit_440 (coe v1) (coe C_Output_58)
      C_Output_58 -> coe du_drop'45'bit_440 (coe v1) (coe C_Input1_56)
      C_Gp_60 v2
        -> coe
             du_drop'45'bit_440
             (coe du_drop'45'bit_440 (coe v1) (coe C_Input1_56))
             (coe C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.≡ᵇ-refl
d_'8801''7495''45'refl_464 ::
  Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'refl_464 = erased
-- Once.CCC.Machine.SMCore.≡ᵇ-ne
d_'8801''7495''45'ne_472 ::
  Integer ->
  Integer ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8801''7495''45'ne_472 = erased
-- Once.CCC.Machine.SMCore.gp-upd-same
d_gp'45'upd'45'same_500 ::
  () ->
  Integer ->
  AgdaAny ->
  (Integer -> AgdaAny) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'upd'45'same_500 = erased
-- Once.CCC.Machine.SMCore.gp-upd-other
d_gp'45'upd'45'other_520 ::
  () ->
  Integer ->
  Integer ->
  AgdaAny ->
  (Integer -> AgdaAny) ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_gp'45'upd'45'other_520 = erased
-- Once.CCC.Machine.SMCore.writeReg-ok
d_writeReg'45'ok_550 ::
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
d_writeReg'45'ok_550 = erased
-- Once.CCC.Machine.SMCore.writeReg-preserves
d_writeReg'45'preserves_666 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'preserves_666 = erased
-- Once.CCC.Machine.SMCore.writeReg-same
d_writeReg'45'same_740 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeReg'45'same_740 = erased
-- Once.CCC.Machine.SMCore.writeReg-read
d_writeReg'45'read_766 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_writeReg'45'read_766 ~v0 ~v1 v2 v3 ~v4
  = du_writeReg'45'read_766 v2 v3
du_writeReg'45'read_766 ::
  T_AbstractReg_54 ->
  T_AbstractReg_54 -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_writeReg'45'read_766 v0 v1
  = coe du_by_780 (coe d__'8799'R__120 (coe v1) (coe v0))
-- Once.CCC.Machine.SMCore._.by
d_by_780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_by_780 ~v0 ~v1 ~v2 ~v3 ~v4 v5 = du_by_780 v5
du_by_780 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_by_780 v0
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v1 v2
        -> if coe v1
             then coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased)
             else coe
                    seq (coe v2) (coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ROpnd
d_ROpnd_784 = ()
data T_ROpnd_784
  = C_ro'45'reg_786 T_AbstractReg_54 |
    C_ro'45'at_788 T_AbstractReg_54 Integer | C_ro'45'lit_790 Integer
-- Once.CCC.Machine.SMCore.ropndLit
d_ropndLit_792 :: T_ROpnd_784 -> Maybe Integer
d_ropndLit_792 v0
  = case coe v0 of
      C_ro'45'reg_786 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_ro'45'at_788 v1 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      C_ro'45'lit_790 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ropndLits
d_ropndLits_802 :: [T_ROpnd_784] -> Integer -> Maybe Integer
d_ropndLits_802 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      (:) v2 v3
        -> case coe v1 of
             0 -> coe d_ropndLit_792 (coe v2)
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe d_ropndLits_802 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ropnds-fit
d_ropnds'45'fit_816 :: Bool -> [T_ROpnd_784] -> Bool
d_ropnds'45'fit_816 v0 v1
  = if coe v0
      then coe v0
      else (case coe v1 of
              [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
              (:) v2 v3
                -> case coe v2 of
                     C_ro'45'reg_786 v4 -> coe d_ropnds'45'fit_816 (coe v0) (coe v3)
                     C_ro'45'at_788 v4 v5 -> coe v0
                     C_ro'45'lit_790 v4 -> coe v0
                     _ -> MAlonzo.RTE.mazUnreachableError
              _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.Cond
d_Cond_834 = ()
data T_Cond_834
  = C_cd'45'tag_836 T_AbstractReg_54 |
    C_cd'45'cmp_838 MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6
                    T_AbstractReg_54 T_ROpnd_784 |
    C_cd'45'zf_840 T_AbstractReg_54 |
    C_cd'45'mem_842 T_AbstractReg_54 Integer
-- Once.CCC.Machine.SMCore.RegOp
d_RegOp_844 = ()
data T_RegOp_844
  = C_out'45'nz_846 | C_out'45'z_848 |
    C_r'45'dead_850 T_AbstractReg_54 |
    C_r'45'bit_852 T_AbstractReg_54 |
    C_r'45'sigop_858 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                     MAlonzo.Code.Once.Spec.Type.T_Ty_8
                     MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 [T_ROpnd_784]
                     T_AbstractReg_54
-- Once.CCC.Machine.SMCore.ListOp
d_ListOp_860 = ()
data T_ListOp_860
  = C_l'45'take_862 T_AbstractReg_54 Integer |
    C_l'45'give_864 T_AbstractReg_54 Integer |
    C_l'45'bump_866 T_AbstractReg_54 Integer |
    C_l'45'bumpt_868 T_AbstractReg_54 Integer | C_l'45'fits_870 |
    C_l'45'room_872 Integer
-- Once.CCC.Machine.SMCore.RegOps
d_RegOps_874 = ()
data T_RegOps_874
  = C_constructor_936 (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool)
                      (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
                       (Integer -> Maybe Integer) -> Bool)
                      Bool Bool Bool Bool Integer Integer
                      (MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
                       MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
                       (Integer -> Maybe Integer) -> Bool)
-- Once.CCC.Machine.SMCore.RegOps.inline
d_inline_910 ::
  T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_inline_910 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.inlineL
d_inlineL_916 ::
  T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_inlineL_916 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.mem-opnd
d_mem'45'opnd_918 :: T_RegOps_874 -> Bool
d_mem'45'opnd_918 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.imm-opnd
d_imm'45'opnd_920 :: T_RegOps_874 -> Bool
d_imm'45'opnd_920 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.alloc-any
d_alloc'45'any_922 :: T_RegOps_874 -> Bool
d_alloc'45'any_922 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.one-list
d_one'45'list_924 :: T_RegOps_874 -> Bool
d_one'45'list_924 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.align-1
d_align'45'1_926 :: T_RegOps_874 -> Integer
d_align'45'1_926 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.sig-clob
d_sig'45'clob_928 :: T_RegOps_874 -> Integer
d_sig'45'clob_928 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.RegOps.rkill
d_rkill_934 ::
  T_RegOps_874 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  (Integer -> Maybe Integer) -> Bool
d_rkill_934 v0
  = case coe v0 of
      C_constructor_936 v1 v2 v3 v4 v5 v6 v7 v8 v9 -> coe v9
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.sv-nz
d_sv'45'nz_940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_StoredValue_64
d_sv'45'nz_940 ~v0 v1 = du_sv'45'nz_940 v1
du_sv'45'nz_940 :: T_StoredValue_64 -> T_StoredValue_64
du_sv'45'nz_940 v0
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
-- Once.CCC.Machine.SMCore.sv-z
d_sv'45'z_948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_StoredValue_64
d_sv'45'z_948 ~v0 v1 = du_sv'45'z_948 v1
du_sv'45'z_948 :: T_StoredValue_64 -> T_StoredValue_64
du_sv'45'z_948 v0
  = case coe v0 of
      C_SV'45'Ptr_68 v1 -> coe C_SV'45'Tag_70 (coe (0 :: Integer))
      C_SV'45'Tag_70 v1
        -> coe
             C_SV'45'Tag_70
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe eqInt (coe v1) (coe (0 :: Integer))) (coe (1 :: Integer))
                (coe (0 :: Integer)))
      C_SV'45'Lit_74 v1 v2 v3
        -> case coe v2 of
             MAlonzo.Code.Once.Type.C_fits'45'int_26
               -> coe
                    C_SV'45'Tag_70
                    (coe
                       MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                       (coe eqInt (coe v3) (coe (0 :: Integer))) (coe (1 :: Integer))
                       (coe (0 :: Integer)))
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe C_SV'45'Tag_70 (coe (0 :: Integer))
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v1 -> coe C_SV'45'Tag_70 (coe (0 :: Integer))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.sv-word
d_sv'45'word_956 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Bool
d_sv'45'word_956 v0 v1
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
                             MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                             (coe v0))))
             MAlonzo.Code.Once.Type.C_fits'45'float_28
               -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
             _ -> MAlonzo.RTE.mazUnreachableError
      C_SV'45'Code_76 v2 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.nz-gate
d_nz'45'gate_964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 -> Bool
d_nz'45'gate_964 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_out'45'ok_154 (coe v1))
      (coe d_sv'45'word_956 (coe v0) (coe d_output_146 (coe v1)))
-- Once.CCC.Machine.SMCore.nz-out
d_nz'45'out_972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'out_972 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_986 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_986 = erased
-- Once.CCC.Machine.SMCore.nz-sv
d_nz'45'sv_992 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'sv_992 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_1006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1006 = erased
-- Once.CCC.Machine.SMCore.nz-both
d_nz'45'both_1014 ::
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_nz'45'both_1014 = erased
-- Once.CCC.Machine.SMCore.bit-word
d_bit'45'word_1020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_bit'45'word_1020 = erased
-- Once.CCC.Machine.SMCore._.pos
d_pos_1030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_pos_1030 = erased
-- Once.CCC.Machine.SMCore._.go
d_go_1040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Data.Nat.Base.T__'8804'__22 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_1040 = erased
-- Once.CCC.Machine.SMCore.LocState
d_LocState_1044 a0 = ()
data T_LocState_1044
  = C_mkLocState_1080 T_Registers_128
                      (AgdaAny -> Integer -> Maybe T_StoredValue_64)
                      (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
                       Maybe T_StoredValue_64)
                      Bool [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58] Bool
                      Bool (Integer -> Bool)
-- Once.CCC.Machine.SMCore.LocState.regs
d_regs_1064 :: T_LocState_1044 -> T_Registers_128
d_regs_1064 v0
  = case coe v0 of
      C_mkLocState_1080 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.stackMem
d_stackMem_1066 ::
  T_LocState_1044 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_stackMem_1066 v0
  = case coe v0 of
      C_mkLocState_1080 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.heapMem
d_heapMem_1068 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_heapMem_1068 v0
  = case coe v0 of
      C_mkLocState_1080 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.halted
d_halted_1070 :: T_LocState_1044 -> Bool
d_halted_1070 v0
  = case coe v0 of
      C_mkLocState_1080 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.ev-log
d_ev'45'log_1072 ::
  T_LocState_1044 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_ev'45'log_1072 v0
  = case coe v0 of
      C_mkLocState_1080 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.left
d_left_1074 :: T_LocState_1044 -> Bool
d_left_1074 v0
  = case coe v0 of
      C_mkLocState_1080 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.faulted
d_faulted_1076 :: T_LocState_1044 -> Bool
d_faulted_1076 v0
  = case coe v0 of
      C_mkLocState_1080 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.LocState.rdead
d_rdead_1078 :: T_LocState_1044 -> Integer -> Bool
d_rdead_1078 v0
  = case coe v0 of
      C_mkLocState_1080 v1 v2 v3 v4 v5 v6 v7 v8 -> coe v8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ending
d_ending_1084 ::
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_ending_1084 v0
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe d_left_1074 (coe v0)) (coe d_faulted_1076 (coe v0))
-- Once.CCC.Machine.SMCore.decodeWs
d_decodeWs_1092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  [T_StoredValue_64] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decodeWs_1092 ~v0 v1 v2 v3 = du_decodeWs_1092 v1 v2 v3
du_decodeWs_1092 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  [T_StoredValue_64] -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decodeWs_1092 v0 v1 v2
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
                       du_decPair_1100 (coe du_decodeWs_1092 (coe v9) (coe v7))
                       (coe du_decodeWs_1092 (coe v8) (coe v6) (coe v2))
                _ -> coe v3
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.decPair
d_decPair_1100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  ([T_StoredValue_64] ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decPair_1100 ~v0 ~v1 ~v2 v3 v4 = du_decPair_1100 v3 v4
du_decPair_1100 ::
  ([T_StoredValue_64] ->
   Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14) ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decPair_1100 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe du_decPair2_1108 (coe v3) (coe v0 v4)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.decPair2
d_decPair2_1108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decPair2_1108 ~v0 ~v1 ~v2 v3 v4 = du_decPair2_1108 v3 v4
du_decPair2_1108 ::
  AgdaAny ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decPair2_1108 v0 v1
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
d_rSigopRes_1148 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
d_rSigopRes_1148 ~v0 v1 v2 v3 = du_rSigopRes_1148 v1 v2 v3
du_rSigopRes_1148 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
du_rSigopRes_1148 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe
             C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
             (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
      MAlonzo.Code.Once.Res.C_returns_12 v3
        -> coe C_SV'45'Lit_74 (coe v0) (coe v1) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.rSigopVal
d_rSigopVal_1162 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> T_StoredValue_64
d_rSigopVal_1162 v0 v1 v2 v3 v4 v5 v6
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
                                     du_rSigopRes_1148 (coe v2) (coe v8)
                                     (coe
                                        MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_226
                                           (coe v0))
                                        v3
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                                           (coe v0))
                                        v10)
                              _ -> MAlonzo.RTE.mazUnreachableError
                       _ -> coe v7
                _ -> coe v7
         _ -> coe v7)
-- Once.CCC.Machine.SMCore.atWord
d_atWord_1182 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  Integer -> T_StoredValue_64 -> Maybe T_StoredValue_64
d_atWord_1182 ~v0 v1 v2 v3 = du_atWord_1182 v1 v2 v3
du_atWord_1182 ::
  T_LocState_1044 ->
  Integer -> T_StoredValue_64 -> Maybe T_StoredValue_64
du_atWord_1182 v0 v1 v2
  = case coe v2 of
      C_SV'45'Ptr_68 v3
        -> case coe v3 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
               -> coe d_stackMem_1066 v0 v4 (addInt (coe v1) (coe v5))
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
               -> coe
                    d_heapMem_1068 v0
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
d_regIn_1210 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> Bool
d_regIn_1210 v0 v1
  = case coe v1 of
      C_Input1_56 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Output_58 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_Gp_60 v2
        -> coe
             ltInt (coe v2)
             (coe MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'gp_144 (coe v0))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.regRd
d_regRd_1222 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 -> T_AbstractReg_54 -> Bool
d_regRd_1222 v0 v1 v2
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_regIn_1210 (coe v0) (coe v2))
      (coe du_reg'45'ok_202 (coe d_regs_1064 (coe v1)) (coe v2))
-- Once.CCC.Machine.SMCore.ifRd
d_ifRd_1232 :: () -> Bool -> Maybe AgdaAny -> Maybe AgdaAny
d_ifRd_1232 ~v0 v1 v2 = du_ifRd_1232 v1 v2
du_ifRd_1232 :: Bool -> Maybe AgdaAny -> Maybe AgdaAny
du_ifRd_1232 v0 v1
  = if coe v0
      then coe v1
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.CCC.Machine.SMCore.opndWord
d_opndWord_1240 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 -> T_ROpnd_784 -> Maybe T_StoredValue_64
d_opndWord_1240 v0 v1 v2
  = case coe v2 of
      C_ro'45'reg_786 v3
        -> coe
             du_ifRd_1232 (coe d_regRd_1222 (coe v0) (coe v1) (coe v3))
             (coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe du_readReg_172 (coe d_regs_1064 (coe v1)) (coe v3)))
      C_ro'45'at_788 v3 v4
        -> coe
             du_ifRd_1232 (coe d_regRd_1222 (coe v0) (coe v1) (coe v3))
             (coe
                du_atWord_1182 (coe v1) (coe v4)
                (coe du_readReg_172 (coe d_regs_1064 (coe v1)) (coe v3)))
      C_ro'45'lit_790 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
             (coe
                C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26)
                (coe
                   MAlonzo.Code.Once.IR.Semantics.Boundary.du_atTarget_62
                   (coe
                      MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230 (coe v0))
                   (coe MAlonzo.Code.Once.Spec.Type.C_Int_32) (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.intOf
d_intOf_1260 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Maybe Integer
d_intOf_1260 ~v0 v1 = du_intOf_1260 v1
du_intOf_1260 :: T_StoredValue_64 -> Maybe Integer
du_intOf_1260 v0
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
d_cmpTest_1266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Arith.CmpOp.T_CmpOp_6 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64 -> Maybe Bool
d_cmpTest_1266 v0 v1 v2 v3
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
                            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                            (coe v0)))
                      (coe v1) (coe v4) (coe v5))))
           (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
           (coe
              MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (coe du_intOf_1260)
              (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v3))
      (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
      (coe
         MAlonzo.Code.Data.Maybe.Base.du_maybe'8242'_44 (coe du_intOf_1260)
         (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18) v2)
-- Once.CCC.Machine.SMCore.zfTest
d_zfTest_1282 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 -> T_AbstractReg_54 -> Maybe Bool
d_zfTest_1282 v0 v1 v2
  = coe
      d_cmpTest_1266 (coe v0)
      (coe MAlonzo.Code.Once.Arith.CmpOp.C_c'45'eq_16)
      (coe
         d_opndWord_1240 (coe v0) (coe v1) (coe C_ro'45'reg_786 (coe v2)))
      (coe
         d_opndWord_1240 (coe v0) (coe v1)
         (coe C_ro'45'lit_790 (coe (0 :: Integer))))
-- Once.CCC.Machine.SMCore.consW
d_consW_1290 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  Maybe [T_StoredValue_64] -> Maybe [T_StoredValue_64]
d_consW_1290 ~v0 v1 v2 = du_consW_1290 v1 v2
du_consW_1290 ::
  Maybe T_StoredValue_64 ->
  Maybe [T_StoredValue_64] -> Maybe [T_StoredValue_64]
du_consW_1290 v0 v1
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
d_opndWords_1300 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 -> [T_ROpnd_784] -> Maybe [T_StoredValue_64]
d_opndWords_1300 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
      (:) v3 v4
        -> coe
             du_consW_1290 (coe d_opndWord_1240 (coe v0) (coe v1) (coe v3))
             (coe d_opndWords_1300 (coe v0) (coe v1) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.decodeM
d_decodeM_1314 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  Maybe [T_StoredValue_64] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_decodeM_1314 ~v0 v1 v2 v3 = du_decodeM_1314 v1 v2 v3
du_decodeM_1314 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  Maybe [T_StoredValue_64] ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_decodeM_1314 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe du_decodeWs_1092 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.rkill
d_rkill_1324 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> T_Registers_128 -> T_Registers_128
d_rkill_1324 ~v0 v1 v2 = du_rkill_1324 v1 v2
du_rkill_1324 :: Bool -> T_Registers_128 -> T_Registers_128
du_rkill_1324 v0 v1
  = coe
      C_mkRegs_156 (coe d_input1_144 (coe v1))
      (coe d_output_146 (coe v1)) (coe d_gp_148 (coe v1))
      (coe d_gp'45'ok_150 (coe v1))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe d_in1'45'ok_152 (coe v1)))
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v0)
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8)
         (coe d_out'45'ok_154 (coe v1)))
-- Once.CCC.Machine.SMCore.rkill-read
d_rkill'45'read_1338 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_Registers_128 ->
  T_AbstractReg_54 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_rkill'45'read_1338 = erased
-- Once.CCC.Machine.SMCore.setReg
d_setReg_1356 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_RegOp_844 -> T_LocState_1044 -> T_Registers_128
d_setReg_1356 v0 v1 v2
  = case coe v1 of
      C_out'45'nz_846
        -> coe
             du_writeReg_184 (d_regs_1064 (coe v2)) (coe C_Output_58)
             (coe
                du_sv'45'nz_940
                (coe du_readReg_172 (coe d_regs_1064 (coe v2)) (coe C_Output_58)))
      C_out'45'z_848
        -> coe
             du_writeReg_184 (d_regs_1064 (coe v2)) (coe C_Output_58)
             (coe
                du_sv'45'z_948
                (coe du_readReg_172 (coe d_regs_1064 (coe v2)) (coe C_Output_58)))
      C_r'45'dead_850 v3
        -> coe du_dropScratch_452 (coe v3) (coe d_regs_1064 (coe v2))
      C_r'45'bit_852 v3
        -> coe
             du_writeReg_184 (d_regs_1064 (coe v2)) v3
             (coe
                du_sv'45'nz_940
                (coe du_readReg_172 (coe d_regs_1064 (coe v2)) (coe v3)))
      C_r'45'sigop_858 v3 v4 v5 v6 v7
        -> coe
             du_writeReg_184
             (coe
                du_rkill_1324
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'rkill_158 v0 v3 v4 v5
                   (d_ropndLits_802 (coe v6)))
                (coe d_regs_1064 (coe v2)))
             v7
             (d_rSigopVal_1162
                (coe v0) (coe v3) (coe v4) (coe v5)
                (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v5))
                (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v4))
                (coe
                   du_decodeM_1314 (coe v3)
                   (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v5))
                   (coe d_opndWords_1300 (coe v0) (coe v2) (coe v6))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.exec-reg-op
d_exec'45'reg'45'op_1384 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_RegOp_844 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'reg'45'op_1384 v0 v1 v2
  = coe
      C_mkLocState_1080 (coe d_setReg_1356 (coe v0) (coe v1) (coe v2))
      (coe d_stackMem_1066 (coe v2)) (coe d_heapMem_1068 (coe v2))
      (coe d_halted_1070 (coe v2)) (coe d_ev'45'log_1072 (coe v2))
      (coe d_left_1074 (coe v2)) (coe d_faulted_1076 (coe v2))
      (coe d_rdead_1078 (coe v2))
-- Once.CCC.Machine.SMCore.AllocMode
d_AllocMode_1390 = ()
data T_AllocMode_1390 = C_Stack_1392 | C_Heap_1394
-- Once.CCC.Machine.SMCore.size-with-aux
d_size'45'with'45'aux_1402 ::
  Integer ->
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
d_size'45'with'45'aux_1402 v0 v1 ~v2 v3 v4
  = du_size'45'with'45'aux_1402 v0 v1 v3 v4
du_size'45'with'45'aux_1402 ::
  Integer ->
  Integer ->
  (Integer -> Integer) ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> Integer
du_size'45'with'45'aux_1402 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v4 v5
        -> if coe v4
             then coe seq (coe v5) (coe v0)
             else coe seq (coe v5) (coe v2 v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.size-with
d_size'45'with_1418 ::
  Integer -> Integer -> (Integer -> Integer) -> Integer -> Integer
d_size'45'with_1418 v0 v1 v2 v3
  = coe
      du_size'45'with'45'aux_1402 (coe v0) (coe v3) (coe v2)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v1))
-- Once.CCC.Machine.SMCore.AllocState
d_AllocState_1430 a0 = ()
data T_AllocState_1430
  = C_mkAllocState_1574 AgdaAny
                        [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] Integer Integer Integer
                        (Integer -> Integer) (Integer -> Bool)
-- Once.CCC.Machine.SMCore.AllocState.current-frame
d_current'45'frame_1560 :: T_AllocState_1430 -> AgdaAny
d_current'45'frame_1560 v0
  = case coe v0 of
      C_mkAllocState_1574 v1 v2 v3 v4 v5 v6 v7 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.saved-frames
d_saved'45'frames_1562 ::
  T_AllocState_1430 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_saved'45'frames_1562 v0
  = case coe v0 of
      C_mkAllocState_1574 v1 v2 v3 v4 v5 v6 v7 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.frame-slots
d_frame'45'slots_1564 :: T_AllocState_1430 -> Integer
d_frame'45'slots_1564 v0
  = case coe v0 of
      C_mkAllocState_1574 v1 v2 v3 v4 v5 v6 v7 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.next-slot
d_next'45'slot_1566 :: T_AllocState_1430 -> Integer
d_next'45'slot_1566 v0
  = case coe v0 of
      C_mkAllocState_1574 v1 v2 v3 v4 v5 v6 v7 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.next-heap-ref
d_next'45'heap'45'ref_1568 :: T_AllocState_1430 -> Integer
d_next'45'heap'45'ref_1568 v0
  = case coe v0 of
      C_mkAllocState_1574 v1 v2 v3 v4 v5 v6 v7 -> coe v5
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.block-size
d_block'45'size_1570 :: T_AllocState_1430 -> Integer -> Integer
d_block'45'size_1570 v0
  = case coe v0 of
      C_mkAllocState_1574 v1 v2 v3 v4 v5 v6 v7 -> coe v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AllocState.freed
d_freed_1572 :: T_AllocState_1430 -> Integer -> Bool
d_freed_1572 v0
  = case coe v0 of
      C_mkAllocState_1574 v1 v2 v3 v4 v5 v6 v7 -> coe v7
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.readStackLoc
d_readStackLoc_1636 ::
  T_LocState_1044 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_1636 v0 v1 v2 = coe d_stackMem_1066 v0 v1 v2
-- Once.CCC.Machine.SMCore.MemOps.readHeapLoc
d_readHeapLoc_1644 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_1644 v0 v1 = coe d_heapMem_1068 v0 v1
-- Once.CCC.Machine.SMCore.MemOps.readLoc
d_readLoc_1650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_1650 ~v0 v1 v2 = du_readLoc_1650 v1 v2
du_readLoc_1650 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_1650 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v2 v3
        -> coe d_stackMem_1066 v0 v2 v3
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v2
        -> coe d_heapMem_1068 v0 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeStackMem-aux
d_writeStackMem'45'aux_1670 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_1670 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7 v8
  = du_writeStackMem'45'aux_1670 v5 v6 v7 v8
du_writeStackMem'45'aux_1670 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_1670 v0 v1 v2 v3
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
d_writeStackMem_1678 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_1678 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_writeStackMem'45'aux_1670
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__118 v0 v2 v5)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796 (coe v3) (coe v6))
      (coe v1 v5 v6) (coe v4)
-- Once.CCC.Machine.SMCore.MemOps.clear-frame-aux
d_clear'45'frame'45'aux_1700 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_1700 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 v7
  = du_clear'45'frame'45'aux_1700 v5 v6 v7
du_clear'45'frame'45'aux_1700 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_1700 v0 v1 v2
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
d_clear'45'frame_1706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_1706 v0 v1 v2 v3 v4 v5
  = coe
      du_clear'45'frame'45'aux_1700
      (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__118 v0 v2 v4)
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'60''63'__3172 (coe v5)
         (coe v3))
      (coe v1 v4 v5)
-- Once.CCC.Machine.SMCore.MemOps.clear-frame-just
d_clear'45'frame'45'just_1730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_1730 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeHeapMem-aux
d_writeHeapMem'45'aux_1782 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_1782 ~v0 ~v1 ~v2 v3 v4 v5
  = du_writeHeapMem'45'aux_1782 v3 v4 v5
du_writeHeapMem'45'aux_1782 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_1782 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2))
             else coe seq (coe v4) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeHeapMem
d_writeHeapMem_1788 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_1788 ~v0 v1 v2 v3 v4
  = du_writeHeapMem_1788 v1 v2 v3 v4
du_writeHeapMem_1788 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_1788 v0 v1 v2 v3
  = coe
      du_writeHeapMem'45'aux_1782
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d__'8799'HL__72 (coe v1)
         (coe v3))
      (coe v0 v3) (coe v2)
-- Once.CCC.Machine.SMCore.MemOps.forgetHeapMem-aux
d_forgetHeapMem'45'aux_1802 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_1802 ~v0 ~v1 ~v2 v3 v4
  = du_forgetHeapMem'45'aux_1802 v3 v4
du_forgetHeapMem'45'aux_1802 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_1802 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             else coe seq (coe v3) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.forgetHeapMem
d_forgetHeapMem_1806 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_1806 ~v0 v1 v2 v3 = du_forgetHeapMem_1806 v1 v2 v3
du_forgetHeapMem_1806 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_1806 v0 v1 v2
  = coe
      du_forgetHeapMem'45'aux_1802
      (coe
         MAlonzo.Code.Once.Memory.HeapAddress.d__'8799'HL__72 (coe v1)
         (coe v2))
      (coe v0 v2)
-- Once.CCC.Machine.SMCore.MemOps.clearBlock-aux
d_clearBlock'45'aux_1818 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_1818 ~v0 ~v1 ~v2 v3 v4
  = du_clearBlock'45'aux_1818 v3 v4
du_clearBlock'45'aux_1818 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_1818 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe
                    seq (coe v3) (coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18)
             else coe seq (coe v3) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.clearBlock
d_clearBlock_1822 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_1822 ~v0 v1 v2 v3 = du_clearBlock_1822 v1 v2 v3
du_clearBlock_1822 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_1822 v0 v1 v2
  = coe
      du_clearBlock'45'aux_1818
      (coe
         MAlonzo.Code.Data.Nat.Properties.d__'8799'__2796
         (coe
            MAlonzo.Code.Once.Memory.HeapAddress.d_ref'45'id_12
            (coe
               MAlonzo.Code.Once.Memory.HeapAddress.d_heap'45'ref_44 (coe v2)))
         (coe v1))
      (coe v0 v2)
-- Once.CCC.Machine.SMCore.MemOps.writeLocToStack
d_writeLocToStack_1830 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_1044
d_writeLocToStack_1830 v0 v1 v2 v3 v4
  = coe
      C_mkLocState_1080 (coe d_regs_1064 (coe v1))
      (coe
         d_writeStackMem_1678 (coe v0) (coe d_stackMem_1066 (coe v1))
         (coe v2) (coe v3) (coe v4))
      (coe d_heapMem_1068 (coe v1)) (coe d_halted_1070 (coe v1))
      (coe d_ev'45'log_1072 (coe v1)) (coe d_left_1074 (coe v1))
      (coe d_faulted_1076 (coe v1)) (coe d_rdead_1078 (coe v1))
-- Once.CCC.Machine.SMCore.MemOps.writeLocToHeap
d_writeLocToHeap_1840 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1044
d_writeLocToHeap_1840 ~v0 v1 v2 v3
  = du_writeLocToHeap_1840 v1 v2 v3
du_writeLocToHeap_1840 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1044
du_writeLocToHeap_1840 v0 v1 v2
  = coe
      C_mkLocState_1080 (coe d_regs_1064 (coe v0))
      (coe d_stackMem_1066 (coe v0))
      (coe
         du_writeHeapMem_1788 (coe d_heapMem_1068 (coe v0)) (coe v1)
         (coe v2))
      (coe d_halted_1070 (coe v0)) (coe d_ev'45'log_1072 (coe v0))
      (coe d_left_1074 (coe v0)) (coe d_faulted_1076 (coe v0))
      (coe d_rdead_1078 (coe v0))
-- Once.CCC.Machine.SMCore.MemOps.writeLoc
d_writeLoc_1848 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044
d_writeLoc_1848 v0 v1 v2 v3
  = case coe v2 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
        -> coe
             d_writeLocToStack_1830 (coe v0) (coe v1) (coe v4) (coe v5) (coe v3)
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
        -> case coe v3 of
             C_SV'45'Ptr_68 v5
               -> coe
                    seq (coe v5)
                    (coe du_writeLocToHeap_1840 (coe v1) (coe v4) (coe v3))
             C_SV'45'Tag_70 v5
               -> coe du_writeLocToHeap_1840 (coe v1) (coe v4) (coe v3)
             C_SV'45'Lit_74 v5 v6 v7
               -> coe du_writeLocToHeap_1840 (coe v1) (coe v4) (coe v3)
             C_SV'45'Code_76 v5
               -> coe du_writeLocToHeap_1840 (coe v1) (coe v4) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-regs
d_writeLoc'45'regs_1898 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_1898 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-halted
d_writeLoc'45'halted_1936 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_1936 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_1976 ::
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_1976 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_1996 ::
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_1996 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_1044 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2024 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2056 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2056 = erased
-- Once.CCC.Machine.SMCore.MemOps.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2334 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2334 = erased
-- Once.CCC.Machine.SMCore.LocSourceExt
d_LocSourceExt_2386 a0 = ()
data T_LocSourceExt_2386
  = C_Loc_2390 MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 |
    C_IndReg_2392 T_AbstractReg_54 | C_IndRegSuc_2394 T_AbstractReg_54
-- Once.CCC.Machine.SMCore.sv-as-loc
d_sv'45'as'45'loc_2398 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_sv'45'as'45'loc_2398 ~v0 v1 = du_sv'45'as'45'loc_2398 v1
du_sv'45'as'45'loc_2398 ::
  T_StoredValue_64 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_sv'45'as'45'loc_2398 v0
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
d_resolveSourceExt_2404 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Registers_128 ->
  T_LocSourceExt_2386 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_resolveSourceExt_2404 ~v0 v1 v2 = du_resolveSourceExt_2404 v1 v2
du_resolveSourceExt_2404 ::
  T_Registers_128 ->
  T_LocSourceExt_2386 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_resolveSourceExt_2404 v0 v1
  = case coe v1 of
      C_Loc_2390 v2
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v2)
      C_IndReg_2392 v2
        -> coe
             du_sv'45'as'45'loc_2398 (coe du_readReg_172 (coe v0) (coe v2))
      C_IndRegSuc_2394 v2
        -> let v3
                 = coe
                     du_sv'45'as'45'loc_2398 (coe du_readReg_172 (coe v0) (coe v2)) in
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
d_Instr_2434 a0 = ()
data T_Instr_2434
  = C_load_2438 T_AbstractReg_54 T_LocSourceExt_2386 |
    C_store_2440 T_LocSourceExt_2386 T_AbstractReg_54 |
    C_mov_2442 T_AbstractReg_54 T_AbstractReg_54
-- Once.CCC.Machine.SMCore.win-pick
d_win'45'pick_2446 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool -> Bool
d_win'45'pick_2446 ~v0 v1 v2 v3 = du_win'45'pick_2446 v1 v2 v3
du_win'45'pick_2446 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool -> Bool
du_win'45'pick_2446 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe
                    seq (coe v4)
                    (coe MAlonzo.Code.Data.Bool.Base.d__'8744'__30 (coe v1) (coe v2))
             else coe seq (coe v4) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame
d_clear'45'frame_2462 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_2462 v0 = coe d_clear'45'frame_1706 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame-aux
d_clear'45'frame'45'aux_2464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_2464 ~v0 = du_clear'45'frame'45'aux_2464
du_clear'45'frame'45'aux_2464 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_2464 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1700 v4 v5 v6
-- Once.CCC.Machine.SMCore.ExecFinal._.clear-frame-just
d_clear'45'frame'45'just_2466 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_2466 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.clearBlock
d_clearBlock_2468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_2468 ~v0 = du_clearBlock_2468
du_clearBlock_2468 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_2468 = coe du_clearBlock_1822
-- Once.CCC.Machine.SMCore.ExecFinal._.clearBlock-aux
d_clearBlock'45'aux_2470 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_2470 ~v0 = du_clearBlock'45'aux_2470
du_clearBlock'45'aux_2470 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_2470 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1818 v2 v3
-- Once.CCC.Machine.SMCore.ExecFinal._.forgetHeapMem
d_forgetHeapMem_2472 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_2472 ~v0 = du_forgetHeapMem_2472
du_forgetHeapMem_2472 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_2472 = coe du_forgetHeapMem_1806
-- Once.CCC.Machine.SMCore.ExecFinal._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_2474 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_2474 ~v0 = du_forgetHeapMem'45'aux_2474
du_forgetHeapMem'45'aux_2474 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_2474 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1802 v2 v3
-- Once.CCC.Machine.SMCore.ExecFinal._.readHeapLoc
d_readHeapLoc_2476 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_2476 v0 v1 = coe d_heapMem_1068 v0 v1
-- Once.CCC.Machine.SMCore.ExecFinal._.readLoc
d_readLoc_2478 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_2478 ~v0 = du_readLoc_2478
du_readLoc_2478 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_2478 = coe du_readLoc_1650
-- Once.CCC.Machine.SMCore.ExecFinal._.readStackLoc
d_readStackLoc_2480 ::
  T_LocState_1044 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_2480 v0 v1 v2 = coe d_stackMem_1066 v0 v1 v2
-- Once.CCC.Machine.SMCore.ExecFinal._.writeHeapMem
d_writeHeapMem_2482 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_2482 ~v0 = du_writeHeapMem_2482
du_writeHeapMem_2482 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_2482 = coe du_writeHeapMem_1788
-- Once.CCC.Machine.SMCore.ExecFinal._.writeHeapMem-aux
d_writeHeapMem'45'aux_2484 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_2484 ~v0 = du_writeHeapMem'45'aux_2484
du_writeHeapMem'45'aux_2484 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_2484 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1782 v2 v3 v4
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc
d_writeLoc_2486 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044
d_writeLoc_2486 v0 = coe d_writeLoc_1848 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-halted
d_writeLoc'45'halted_2488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_2488 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_2490 ::
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_2490 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2492 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2492 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2494 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_1044 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2494 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2496 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-regs
d_writeLoc'45'regs_2498 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_2498 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_2500 ::
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_2500 = erased
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLocToHeap
d_writeLocToHeap_2502 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1044
d_writeLocToHeap_2502 ~v0 = du_writeLocToHeap_2502
du_writeLocToHeap_2502 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1044
du_writeLocToHeap_2502 = coe du_writeLocToHeap_1840
-- Once.CCC.Machine.SMCore.ExecFinal._.writeLocToStack
d_writeLocToStack_2504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_1044
d_writeLocToStack_2504 v0 = coe d_writeLocToStack_1830 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeStackMem
d_writeStackMem_2506 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_2506 v0 = coe d_writeStackMem_1678 (coe v0)
-- Once.CCC.Machine.SMCore.ExecFinal._.writeStackMem-aux
d_writeStackMem'45'aux_2508 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_2508 ~v0 = du_writeStackMem'45'aux_2508
du_writeStackMem'45'aux_2508 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_2508 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1670 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-with-value
d_exec'45'load'45'with'45'value_2510 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'with'45'value_2510 ~v0 v1 v2
  = du_exec'45'load'45'with'45'value_2510 v1 v2
du_exec'45'load'45'with'45'value_2510 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'with'45'value_2510 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_1080
                  (coe du_writeReg_184 (d_regs_1064 (coe v3)) v0 v2)
                  (coe d_stackMem_1066 (coe v3)) (coe d_heapMem_1068 (coe v3))
                  (coe d_halted_1070 (coe v3)) (coe d_ev'45'log_1072 (coe v3))
                  (coe d_left_1074 (coe v3)) (coe d_faulted_1076 (coe v3))
                  (coe d_rdead_1078 (coe v3)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v2))
                  (coe d_stackMem_1066 (coe v2)) (coe d_heapMem_1068 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v2)) (coe d_left_1074 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_2522 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'via'45'resolved_2522 ~v0 v1 v2
  = du_exec'45'load'45'via'45'resolved_2522 v1 v2
du_exec'45'load'45'via'45'resolved_2522 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'via'45'resolved_2522 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 ->
                coe
                  du_exec'45'load'45'with'45'value_2510 v0
                  (coe du_readLoc_1650 (coe v3) (coe v2)) v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v2))
                  (coe d_stackMem_1066 (coe v2)) (coe d_heapMem_1068 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v2)) (coe d_left_1074 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-load-value
d_rec'45'load'45'value_2534 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1044 -> T_LocState_1044
d_rec'45'load'45'value_2534 ~v0 v1 v2
  = du_rec'45'load'45'value_2534 v1 v2
du_rec'45'load'45'value_2534 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1044 -> T_LocState_1044
du_rec'45'load'45'value_2534 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 ->
                coe
                  C_mkLocState_1080
                  (coe du_writeReg_184 (d_regs_1064 (coe v4)) v0 v2)
                  (coe d_stackMem_1066 (coe v4)) (coe d_heapMem_1068 (coe v4))
                  (coe d_halted_1070 (coe v4)) (coe d_ev'45'log_1072 (coe v4))
                  (coe d_left_1074 (coe v4)) (coe d_faulted_1076 (coe v4))
                  (coe d_rdead_1078 (coe v4)))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                if coe v2
                  then coe
                         (\ v3 ->
                            coe
                              C_mkLocState_1080
                              (coe du_drop'45'bit_440 (coe d_regs_1064 (coe v3)) (coe v0))
                              (coe d_stackMem_1066 (coe v3)) (coe d_heapMem_1068 (coe v3))
                              (coe d_halted_1070 (coe v3)) (coe d_ev'45'log_1072 (coe v3))
                              (coe d_left_1074 (coe v3)) (coe d_faulted_1076 (coe v3))
                              (coe d_rdead_1078 (coe v3)))
                  else coe
                         (\ v3 ->
                            coe
                              C_mkLocState_1080 (coe d_regs_1064 (coe v3))
                              (coe d_stackMem_1066 (coe v3)) (coe d_heapMem_1068 (coe v3))
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                              (coe d_ev'45'log_1072 (coe v3)) (coe d_left_1074 (coe v3))
                              (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                              (coe d_rdead_1078 (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-load
d_rec'45'load_2552 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_rec'45'load_2552 ~v0 v1 v2 v3 = du_rec'45'load_2552 v1 v2 v3
du_rec'45'load_2552 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_rec'45'load_2552 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             (\ v4 ->
                coe
                  du_rec'45'load'45'value_2534 v0
                  (coe du_readLoc_1650 (coe v4) (coe v3)) (coe d_rdead_1078 v4 v1)
                  v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v3))
                  (coe d_stackMem_1066 (coe v3)) (coe d_heapMem_1068 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v3)) (coe d_left_1074 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-forget
d_rec'45'forget_2568 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_rec'45'forget_2568 ~v0 v1 v2 = du_rec'45'forget_2568 v1 v2
du_rec'45'forget_2568 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_rec'45'forget_2568 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> case coe v2 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v3 v4
               -> coe
                    (\ v5 ->
                       coe
                         C_mkLocState_1080 (coe d_regs_1064 (coe v5))
                         (coe d_stackMem_1066 (coe v5)) (coe d_heapMem_1068 (coe v5))
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                         (coe d_ev'45'log_1072 (coe v5)) (coe d_left_1074 (coe v5))
                         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                         (coe d_rdead_1078 (coe v5)))
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v3
               -> coe
                    (\ v4 ->
                       coe
                         C_mkLocState_1080 (coe d_regs_1064 (coe v4))
                         (coe d_stackMem_1066 (coe v4))
                         (coe du_forgetHeapMem_1806 (coe d_heapMem_1068 (coe v4)) (coe v3))
                         (coe d_halted_1070 (coe v4)) (coe d_ev'45'log_1072 (coe v4))
                         (coe d_left_1074 (coe v4)) (coe d_faulted_1076 (coe v4))
                         (coe
                            du_gp'45'upd_160 (coe v0)
                            (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                            (coe d_rdead_1078 (coe v4))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v2))
                  (coe d_stackMem_1066 (coe v2)) (coe d_heapMem_1068 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v2)) (coe d_left_1074 (coe v2))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v2)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_2584 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'via'45'resolved_2584 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             (\ v3 v4 -> d_writeLoc_1848 (coe v0) (coe v4) (coe v2) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v3))
                  (coe d_stackMem_1066 (coe v3)) (coe d_heapMem_1068 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v3)) (coe d_left_1074 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.rec-store
d_rec'45'store_2594 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_rec'45'store_2594 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44 (coe v3)
      (coe d_exec'45'store'45'via'45'resolved_2584 v0 v2 v4 v5)
      (coe du_rec'45'forget_2568 v1 v2 v5)
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_2606 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'at'45'resolved_2606 ~v0 v1 v2 v3
  = du_exec'45'load'45'at'45'resolved_2606 v1 v2 v3
du_exec'45'load'45'at'45'resolved_2606 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'at'45'resolved_2606 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             (\ v4 ->
                coe
                  du_exec'45'load'45'with'45'value_2510 v1
                  (coe
                     du_readLoc_1650 (coe v4) (coe du_offsetLoc_90 (coe v3) (coe v0)))
                  v4)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v3 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v3))
                  (coe d_stackMem_1066 (coe v3)) (coe d_heapMem_1068 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v3)) (coe d_left_1074 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v3)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.in-block?
d_in'45'block'63'_2622 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_2622 ~v0 v1 v2 = du_in'45'block'63'_2622 v1 v2
du_in'45'block'63'_2622 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_2622 v0 v1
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
d_exec'45'store'45'in'45'block_2630 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'in'45'block_2630 v0 v1
  = if coe v1
      then coe
             (\ v2 v3 v4 -> d_writeLoc_1848 (coe v0) (coe v4) (coe v2) (coe v3))
      else coe
             (\ v2 v3 v4 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v4))
                  (coe d_stackMem_1066 (coe v4)) (coe d_heapMem_1068 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v4)) (coe d_left_1074 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v4)))
-- Once.CCC.Machine.SMCore.ExecFinal.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_2640 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'at'45'resolved_2640 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             (\ v5 v6 ->
                coe
                  d_exec'45'store'45'in'45'block_2630 v0
                  (coe
                     du_in'45'block'63'_2622 (coe v1)
                     (coe du_offsetLoc_90 (coe v4) (coe v2)))
                  (coe du_offsetLoc_90 (coe v4) (coe v2)) v5 v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v4 v5 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v5))
                  (coe d_stackMem_1066 (coe v5)) (coe d_heapMem_1068 (coe v5))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v5)) (coe d_left_1074 (coe v5))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v5)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-addr-in-block
d_exec'45'addr'45'in'45'block_2658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'addr'45'in'45'block_2658 ~v0 v1 v2
  = du_exec'45'addr'45'in'45'block_2658 v1 v2
du_exec'45'addr'45'in'45'block_2658 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'addr'45'in'45'block_2658 v0 v1
  = if coe v1
      then coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_1080
                  (coe
                     du_writeReg_184 (d_regs_1064 (coe v3)) v0
                     (coe C_SV'45'Ptr_68 (coe v2)))
                  (coe d_stackMem_1066 (coe v3)) (coe d_heapMem_1068 (coe v3))
                  (coe d_halted_1070 (coe v3)) (coe d_ev'45'log_1072 (coe v3))
                  (coe d_left_1074 (coe v3)) (coe d_faulted_1076 (coe v3))
                  (coe d_rdead_1078 (coe v3)))
      else coe
             (\ v2 v3 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v3))
                  (coe d_stackMem_1066 (coe v3)) (coe d_heapMem_1068 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v3)) (coe d_left_1074 (coe v3))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v3)))
-- Once.CCC.Machine.SMCore.ExecFinal.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_2670 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'addr'45'at'45'resolved_2670 ~v0 v1 v2 v3 v4
  = du_exec'45'addr'45'at'45'resolved_2670 v1 v2 v3 v4
du_exec'45'addr'45'at'45'resolved_2670 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'addr'45'at'45'resolved_2670 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             (\ v5 ->
                coe
                  du_exec'45'addr'45'in'45'block_2658 v0
                  (coe
                     du_in'45'block'63'_2622 (coe v1)
                     (coe du_offsetLoc_90 (coe v4) (coe v2)))
                  (coe du_offsetLoc_90 (coe v4) (coe v2)) v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             (\ v4 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v4))
                  (coe d_stackMem_1066 (coe v4)) (coe d_heapMem_1068 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v4)) (coe d_left_1074 (coe v4))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.live-frames
d_live'45'frames_2690 ::
  T_AllocState_1430 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_2690 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1560 (coe v0))
         (coe d_frame'45'slots_1564 (coe v0)))
      (coe d_saved'45'frames_1562 (coe v0))
-- Once.CCC.Machine.SMCore.ExecFinal.in-window
d_in'45'window_2694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_2694 v0 v1 v2 v3
  = case coe v1 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v4 v5
        -> case coe v4 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
               -> coe
                    du_win'45'pick_2446
                    (coe MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__118 v0 v6 v2)
                    (coe ltInt (coe v3) (coe v7))
                    (coe d_in'45'window_2694 (coe v0) (coe v5) (coe v2) (coe v3))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate
d_stack'45'gate_2710 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_2710 ~v0 v1 v2 = du_stack'45'gate_2710 v1 v2
du_stack'45'gate_2710 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_2710 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      else coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
-- Once.CCC.Machine.SMCore.ExecFinal.live-size
d_live'45'size_2714 :: T_AllocState_1430 -> Integer -> Integer
d_live'45'size_2714 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1572 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1570 v0 v1)
-- Once.CCC.Machine.SMCore.ExecFinal.rec-at
d_rec'45'at_2720 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_2720 ~v0 v1 v2 = du_rec'45'at_2720 v1 v2
du_rec'45'at_2720 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_2720 v0 v1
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
d_rec'45'gate_2724 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_2724 ~v0 v1 v2 = du_rec'45'gate_2724 v1 v2
du_rec'45'gate_2724 ::
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_2724 v0 v1
  = coe
      du_rec'45'at_2720 (coe d_next'45'heap'45'ref_1568 (coe v0))
      (coe v1)
-- Once.CCC.Machine.SMCore.ExecFinal.frame-gate
d_frame'45'gate_2730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_2730 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> case coe v4 of
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v5 v6
               -> coe
                    du_stack'45'gate_2710
                    (coe
                       d_in'45'window_2694 (coe v0)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                             (coe d_current'45'frame_1560 (coe v1))
                             (coe d_frame'45'slots_1564 (coe v1)))
                          (coe d_saved'45'frames_1562 (coe v1)))
                       (coe v5) (coe addInt (coe v2) (coe v6)))
                    (coe v4)
             MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v5 -> coe v3
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.heap-gate
d_heap'45'gate_2750 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_2750 ~v0 v1 = du_heap'45'gate_2750 v1
du_heap'45'gate_2750 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_2750 v0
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
d_stack'45'gate'45'or_2758 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_2758 ~v0 v1 ~v2
  = du_stack'45'gate'45'or_2758 v1
du_stack'45'gate'45'or_2758 ::
  Bool -> MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_2758 v0
  = if coe v0
      then coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      else coe MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 erased
-- Once.CCC.Machine.SMCore.ExecFinal.stack-gate-true
d_stack'45'gate'45'true_2768 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_2768 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.gate-or
d_gate'45'or_2780 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_2780 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v4 v5
        -> coe
             du_stack'45'gate'45'or_2758
             (coe
                d_in'45'window_2694 (coe v0)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                      (coe d_current'45'frame_1560 (coe v1))
                      (coe d_frame'45'slots_1564 (coe v1)))
                   (coe d_saved'45'frames_1562 (coe v1)))
                (coe v4) (coe addInt (coe v2) (coe v5)))
      MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18 v4
        -> coe MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 erased
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.range-ok
d_range'45'ok_2796 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_2796 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                C_SV'45'Ptr_68 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
                         -> coe
                              d_in'45'window_2694 (coe v0) (coe v1) (coe v6)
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
d_ans'45'ok_2824 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_2824 v0 v1 v2 v3
  = case coe v2 of
      0 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> let v4 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (case coe v3 of
                C_SV'45'Ptr_68 v5
                  -> case coe v5 of
                       MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16 v6 v7
                         -> coe
                              d_in'45'window_2694 (coe v0) (coe v1) (coe v6)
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
d_same'45'frame_2854 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_2854 ~v0 ~v1 v2 v3 = du_same'45'frame_2854 v2 v3
du_same'45'frame_2854 ::
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_2854 v0 v1
  = case coe v0 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v2 v3
        -> if coe v2
             then coe seq (coe v3) (coe v1)
             else coe seq (coe v3) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.after-arg
d_after'45'arg_2858 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_2858 v0 v1 v2 v3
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
                                               du_same'45'frame_2854
                                               (coe
                                                  MAlonzo.Code.Once.CCC.FrameSemantics.d__'8799'F__118
                                                  v0 v7 v10)
                                               (coe ltInt (coe addInt (coe v4) (coe v8)) (coe v11))
                                        _ -> coe v5
                                 _ -> coe v5
                          _ -> coe v5
                   _ -> coe v5))
-- Once.CCC.Machine.SMCore.ExecFinal.exec
d_exec_2872 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2434 -> T_LocState_1044 -> T_LocState_1044
d_exec_2872 v0 v1
  = case coe v1 of
      C_load_2438 v2 v3
        -> coe
             (\ v4 ->
                coe
                  du_exec'45'load'45'via'45'resolved_2522 v2
                  (coe du_resolveSourceExt_2404 (coe d_regs_1064 (coe v4)) (coe v3))
                  v4)
      C_store_2440 v2 v3
        -> coe
             (\ v4 ->
                coe
                  d_exec'45'store'45'via'45'resolved_2584 v0
                  (coe du_resolveSourceExt_2404 (coe d_regs_1064 (coe v4)) (coe v2))
                  (coe du_readReg_172 (coe d_regs_1064 (coe v4)) (coe v3)) v4)
      C_mov_2442 v2 v3
        -> coe
             (\ v4 ->
                coe
                  C_mkLocState_1080
                  (coe
                     du_writeReg_184 (d_regs_1064 (coe v4)) v2
                     (coe du_readReg_172 (coe d_regs_1064 (coe v4)) (coe v3)))
                  (coe d_stackMem_1066 (coe v4)) (coe d_heapMem_1068 (coe v4))
                  (coe d_halted_1070 (coe v4)) (coe d_ev'45'log_1072 (coe v4))
                  (coe d_left_1074 (coe v4)) (coe d_faulted_1076 (coe v4))
                  (coe d_rdead_1078 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-just
d_exec'45'load'45'just_2898 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_2898 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.exec-load-nothing
d_exec'45'load'45'nothing_2904 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_2904 = erased
-- Once.CCC.Machine.SMCore.ExecFinal.execList
d_execList_2906 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2434] -> T_LocState_1044 -> T_LocState_1044
d_execList_2906 v0 v1 v2
  = case coe v1 of
      [] -> coe v2
      (:) v3 v4
        -> let v5 = d_halted_1070 (coe v2) in
           coe
             (if coe v5
                then coe v2
                else coe
                       d_execList_2906 (coe v0) (coe v4) (coe d_exec_2872 v0 v3 v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame
d_clear'45'frame_2938 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_2938 v0 = coe d_clear'45'frame_1706 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame-aux
d_clear'45'frame'45'aux_2940 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_2940 ~v0 = du_clear'45'frame'45'aux_2940
du_clear'45'frame'45'aux_2940 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_2940 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1700 v4 v5 v6
-- Once.CCC.Machine.SMCore.ExecLemmas._.clear-frame-just
d_clear'45'frame'45'just_2942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_2942 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.clearBlock
d_clearBlock_2944 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_2944 ~v0 = du_clearBlock_2944
du_clearBlock_2944 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_2944 = coe du_clearBlock_1822
-- Once.CCC.Machine.SMCore.ExecLemmas._.clearBlock-aux
d_clearBlock'45'aux_2946 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_2946 ~v0 = du_clearBlock'45'aux_2946
du_clearBlock'45'aux_2946 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_2946 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1818 v2 v3
-- Once.CCC.Machine.SMCore.ExecLemmas._.forgetHeapMem
d_forgetHeapMem_2948 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_2948 ~v0 = du_forgetHeapMem_2948
du_forgetHeapMem_2948 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_2948 = coe du_forgetHeapMem_1806
-- Once.CCC.Machine.SMCore.ExecLemmas._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_2950 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_2950 ~v0 = du_forgetHeapMem'45'aux_2950
du_forgetHeapMem'45'aux_2950 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_2950 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1802 v2 v3
-- Once.CCC.Machine.SMCore.ExecLemmas._.readHeapLoc
d_readHeapLoc_2952 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_2952 v0 v1 = coe d_heapMem_1068 v0 v1
-- Once.CCC.Machine.SMCore.ExecLemmas._.readLoc
d_readLoc_2954 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_2954 ~v0 = du_readLoc_2954
du_readLoc_2954 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_2954 = coe du_readLoc_1650
-- Once.CCC.Machine.SMCore.ExecLemmas._.readStackLoc
d_readStackLoc_2956 ::
  T_LocState_1044 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_2956 v0 v1 v2 = coe d_stackMem_1066 v0 v1 v2
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeHeapMem
d_writeHeapMem_2958 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_2958 ~v0 = du_writeHeapMem_2958
du_writeHeapMem_2958 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_2958 = coe du_writeHeapMem_1788
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeHeapMem-aux
d_writeHeapMem'45'aux_2960 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_2960 ~v0 = du_writeHeapMem'45'aux_2960
du_writeHeapMem'45'aux_2960 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_2960 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1782 v2 v3 v4
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc
d_writeLoc_2962 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044
d_writeLoc_2962 v0 = coe d_writeLoc_1848 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-halted
d_writeLoc'45'halted_2964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_2964 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_2966 ::
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_2966 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_2968 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_2968 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2970 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_1044 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_2970 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_2972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_2972 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-regs
d_writeLoc'45'regs_2974 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_2974 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_2976 ::
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_2976 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLocToHeap
d_writeLocToHeap_2978 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1044
d_writeLocToHeap_2978 ~v0 = du_writeLocToHeap_2978
du_writeLocToHeap_2978 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1044
du_writeLocToHeap_2978 = coe du_writeLocToHeap_1840
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeLocToStack
d_writeLocToStack_2980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_1044
d_writeLocToStack_2980 v0 = coe d_writeLocToStack_1830 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeStackMem
d_writeStackMem_2982 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_2982 v0 = coe d_writeStackMem_1678 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.writeStackMem-aux
d_writeStackMem'45'aux_2984 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_2984 ~v0 = du_writeStackMem'45'aux_2984
du_writeStackMem'45'aux_2984 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_2984 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1670 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.ExecLemmas._.after-arg
d_after'45'arg_2988 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_2988 v0 = coe d_after'45'arg_2858 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.ans-ok
d_ans'45'ok_2990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_2990 v0 = coe d_ans'45'ok_2824 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec
d_exec_2992 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2434 -> T_LocState_1044 -> T_LocState_1044
d_exec_2992 v0 = coe d_exec_2872 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_2994 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'addr'45'at'45'resolved_2994 ~v0
  = du_exec'45'addr'45'at'45'resolved_2994
du_exec'45'addr'45'at'45'resolved_2994 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'addr'45'at'45'resolved_2994
  = coe du_exec'45'addr'45'at'45'resolved_2670
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_2996 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'addr'45'in'45'block_2996 ~v0
  = du_exec'45'addr'45'in'45'block_2996
du_exec'45'addr'45'in'45'block_2996 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'addr'45'in'45'block_2996
  = coe du_exec'45'addr'45'in'45'block_2658
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_2998 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'at'45'resolved_2998 ~v0
  = du_exec'45'load'45'at'45'resolved_2998
du_exec'45'load'45'at'45'resolved_2998 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'at'45'resolved_2998
  = coe du_exec'45'load'45'at'45'resolved_2606
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-just
d_exec'45'load'45'just_3000 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_3000 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-nothing
d_exec'45'load'45'nothing_3002 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_3002 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_3004 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'via'45'resolved_3004 ~v0
  = du_exec'45'load'45'via'45'resolved_3004
du_exec'45'load'45'via'45'resolved_3004 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'via'45'resolved_3004
  = coe du_exec'45'load'45'via'45'resolved_2522
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-load-with-value
d_exec'45'load'45'with'45'value_3006 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'with'45'value_3006 ~v0
  = du_exec'45'load'45'with'45'value_3006
du_exec'45'load'45'with'45'value_3006 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'with'45'value_3006
  = coe du_exec'45'load'45'with'45'value_2510
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_3008 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'at'45'resolved_3008 v0
  = coe d_exec'45'store'45'at'45'resolved_2640 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-in-block
d_exec'45'store'45'in'45'block_3010 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'in'45'block_3010 v0
  = coe d_exec'45'store'45'in'45'block_2630 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_3012 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'via'45'resolved_3012 v0
  = coe d_exec'45'store'45'via'45'resolved_2584 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.execList
d_execList_3014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2434] -> T_LocState_1044 -> T_LocState_1044
d_execList_3014 v0 = coe d_execList_2906 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.frame-gate
d_frame'45'gate_3016 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_3016 v0 = coe d_frame'45'gate_2730 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.gate-or
d_gate'45'or_3018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_3018 v0 = coe d_gate'45'or_2780 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.heap-gate
d_heap'45'gate_3020 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_3020 ~v0 = du_heap'45'gate_3020
du_heap'45'gate_3020 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_3020 = coe du_heap'45'gate_2750
-- Once.CCC.Machine.SMCore.ExecLemmas._.in-block?
d_in'45'block'63'_3022 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_3022 ~v0 = du_in'45'block'63'_3022
du_in'45'block'63'_3022 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_3022 = coe du_in'45'block'63'_2622
-- Once.CCC.Machine.SMCore.ExecLemmas._.in-window
d_in'45'window_3024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_3024 v0 = coe d_in'45'window_2694 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.live-frames
d_live'45'frames_3026 ::
  T_AllocState_1430 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_3026 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1560 (coe v0))
         (coe d_frame'45'slots_1564 (coe v0)))
      (coe d_saved'45'frames_1562 (coe v0))
-- Once.CCC.Machine.SMCore.ExecLemmas._.live-size
d_live'45'size_3028 :: T_AllocState_1430 -> Integer -> Integer
d_live'45'size_3028 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1572 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1570 v0 v1)
-- Once.CCC.Machine.SMCore.ExecLemmas._.range-ok
d_range'45'ok_3030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_3030 v0 = coe d_range'45'ok_2796 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-at
d_rec'45'at_3032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_3032 ~v0 = du_rec'45'at_3032
du_rec'45'at_3032 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_3032 = coe du_rec'45'at_2720
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-forget
d_rec'45'forget_3034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_rec'45'forget_3034 ~v0 = du_rec'45'forget_3034
du_rec'45'forget_3034 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_rec'45'forget_3034 = coe du_rec'45'forget_2568
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-gate
d_rec'45'gate_3036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_3036 ~v0 = du_rec'45'gate_3036
du_rec'45'gate_3036 ::
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_3036 = coe du_rec'45'gate_2724
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-load
d_rec'45'load_3038 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_rec'45'load_3038 ~v0 = du_rec'45'load_3038
du_rec'45'load_3038 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_rec'45'load_3038 = coe du_rec'45'load_2552
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-load-value
d_rec'45'load'45'value_3040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1044 -> T_LocState_1044
d_rec'45'load'45'value_3040 ~v0 = du_rec'45'load'45'value_3040
du_rec'45'load'45'value_3040 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1044 -> T_LocState_1044
du_rec'45'load'45'value_3040 = coe du_rec'45'load'45'value_2534
-- Once.CCC.Machine.SMCore.ExecLemmas._.rec-store
d_rec'45'store_3042 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_rec'45'store_3042 v0 = coe d_rec'45'store_2594 (coe v0)
-- Once.CCC.Machine.SMCore.ExecLemmas._.same-frame
d_same'45'frame_3044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_3044 ~v0 = du_same'45'frame_3044
du_same'45'frame_3044 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_3044 v0 v1 v2 = coe du_same'45'frame_2854 v1 v2
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate
d_stack'45'gate_3046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_3046 ~v0 = du_stack'45'gate_3046
du_stack'45'gate_3046 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_3046 = coe du_stack'45'gate_2710
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate-or
d_stack'45'gate'45'or_3048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_3048 ~v0 = du_stack'45'gate'45'or_3048
du_stack'45'gate'45'or_3048 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_3048 v0 v1
  = coe du_stack'45'gate'45'or_2758 v0
-- Once.CCC.Machine.SMCore.ExecLemmas._.stack-gate-true
d_stack'45'gate'45'true_3050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_3050 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.resolved-readLoc
d_resolved'45'readLoc_3052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 -> T_LocSourceExt_2386 -> Maybe T_StoredValue_64
d_resolved'45'readLoc_3052 ~v0 v1 v2
  = du_resolved'45'readLoc_3052 v1 v2
du_resolved'45'readLoc_3052 ::
  T_LocState_1044 -> T_LocSourceExt_2386 -> Maybe T_StoredValue_64
du_resolved'45'readLoc_3052 v0 v1
  = let v2
          = coe
              du_resolveSourceExt_2404 (coe d_regs_1064 (coe v0)) (coe v1) in
    coe
      (case coe v2 of
         MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
           -> coe du_readLoc_1650 (coe v0) (coe v3)
         MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2
         _ -> MAlonzo.RTE.mazUnreachableError)
-- Once.CCC.Machine.SMCore.ExecLemmas.load-result
d_load'45'result_3082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2386 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'result_3082 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-reg
d_load'45'preserves'45'reg_3152 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2386 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'reg_3152 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-failed-resolve-preserves
d_load'45'failed'45'resolve'45'preserves_3228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2386 ->
  T_LocState_1044 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'failed'45'resolve'45'preserves_3228 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-failed-read-preserves
d_load'45'failed'45'read'45'preserves_3258 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2386 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'failed'45'read'45'preserves_3258 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-stackMem
d_load'45'preserves'45'stackMem_3314 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2386 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'stackMem_3314 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-heapMem
d_load'45'preserves'45'heapMem_3366 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2386 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'heapMem_3366 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-result
d_mov'45'result_3418 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'result_3418 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-reg
d_mov'45'preserves'45'reg_3434 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_1044 ->
  T_AbstractReg_54 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'reg_3434 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-stackMem
d_mov'45'preserves'45'stackMem_3452 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'stackMem_3452 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.mov-preserves-heapMem
d_mov'45'preserves'45'heapMem_3466 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_AbstractReg_54 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_mov'45'preserves'45'heapMem_3466 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-preserves-halted
d_load'45'preserves'45'halted_3484 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2386 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'preserves'45'halted_3484 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.load-no-halt
d_load'45'no'45'halt_3550 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocSourceExt_2386 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'no'45'halt_3550 = erased
-- Once.CCC.Machine.SMCore.ExecLemmas.readLoc-stackMem-eq
d_readLoc'45'stackMem'45'eq_3574 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_readLoc'45'stackMem'45'eq_3574 = erased
-- Once.CCC.Machine.SMCore.FlatCtrl
d_FlatCtrl_3602 = ()
data T_FlatCtrl_3602
  = C_c'45'label_3604 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'jmp_3606 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'branch'45'tag'45'zero_3608 MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'branch'45'reg_3610 T_Cond_834 Bool
                              MAlonzo.Code.Once.CCC.Label.T_LabelId_6 |
    C_c'45'entry_3612 MAlonzo.Code.Once.CCC.Label.T_EntryId_22
                      Integer |
    C_c'45'ret_3614 Integer |
    C_c'45'call'45'fn_3616 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 |
    C_c'45'start_3618 Integer Integer | C_c'45'leave_3620 |
    C_c'45'push_3622 T_AbstractReg_54 |
    C_c'45'pop_3624 T_AbstractReg_54 |
    C_c'45'push'45'at_3626 T_AbstractReg_54 Integer |
    C_c'45'keep_3628 T_AbstractReg_54 |
    C_c'45'call'45'top_3630 MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6
-- Once.CCC.Machine.SMCore.rec-size
d_rec'45'size_3638 :: Integer
d_rec'45'size_3638 = coe (64 :: Integer)
-- Once.CCC.Machine.SMCore.RecW
d_RecW_3640 :: Integer -> ()
d_RecW_3640 = erased
-- Once.CCC.Machine.SMCore.recw-<
d_recw'45''60'_3646 ::
  Integer -> AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
d_recw'45''60'_3646 ~v0 v1 = du_recw'45''60'_3646 v1
du_recw'45''60'_3646 ::
  AgdaAny -> MAlonzo.Code.Data.Nat.Base.T__'8804'__22
du_recw'45''60'_3646 v0 = coe v0
-- Once.CCC.Machine.SMCore.start-stack-words
d_start'45'stack'45'words_3652 :: Integer
d_start'45'stack'45'words_3652 = coe (32768 :: Integer)
-- Once.CCC.Machine.SMCore.Room
d_Room_3654 = ()
data T_Room_3654 = C_room_3664 Integer Integer
-- Once.CCC.Machine.SMCore.Room.room-h
d_room'45'h_3660 :: T_Room_3654 -> Integer
d_room'45'h_3660 v0
  = case coe v0 of
      C_room_3664 v1 v2 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Room.room-s
d_room'45's_3662 :: T_Room_3654 -> Integer
d_room'45's_3662 v0
  = case coe v0 of
      C_room_3664 v1 v2 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.Place
d_Place_3666 = ()
data T_Place_3666
  = C_p'45'slot_3668 Integer |
    C_p'45'at_3670 T_AbstractReg_54 Integer | C_p'45'rec_3672 Integer
-- Once.CCC.Machine.SMCore.Src
d_Src_3674 = ()
data T_Src_3674
  = C_s'45'reg_3676 T_AbstractReg_54 |
    C_s'45'word_3678 T_Place_3666 | C_s'45'addr'45'slot_3680 Integer |
    C_s'45'addr'45'at_3682 T_AbstractReg_54 Integer |
    C_s'45'tag_3684 Integer |
    C_s'45'const_3690 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                      MAlonzo.Code.Once.Type.T_FitsInReg_24 AgdaAny |
    C_s'45'code_3692 MAlonzo.Code.Once.CCC.Label.T_LabelId_6
-- Once.CCC.Machine.SMCore.AbstractInstr
d_AbstractInstr_3694 = ()
data T_AbstractInstr_3694
  = C_instr'45'load_3696 T_Src_3674 T_AbstractReg_54 |
    C_instr'45'store_3698 T_AbstractReg_54 T_Place_3666 |
    C_instr'45'call'45'closure_3700 |
    C_instr'45'sigop_3706 MAlonzo.Code.Once.Spec.Type.T_Ty_8
                          MAlonzo.Code.Once.Spec.Type.T_Ty_8
                          MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 |
    C_instr'45'save'45'closure'45'reg_3708 |
    C_instr'45'alloc'45'heap_3710 T_AbstractReg_54 Integer |
    C_instr'45'reg'45'op_3712 T_RegOp_844 |
    C_instr'45'ctrl_3714 T_FlatCtrl_3602 |
    C_instr'45'free'45'heap_3716 Integer |
    C_instr'45'room_3718 T_Room_3654 |
    C_instr'45'free'45'chain_3720 Integer |
    C_instr'45'list_3722 T_ListOp_860
-- Once.CCC.Machine.SMCore.free-link
d_free'45'link_3724 :: Integer
d_free'45'link_3724 = coe (0 :: Integer)
-- Once.CCC.Machine.SMCore.CallI
d_CallI_3780 :: T_AbstractInstr_3694 -> ()
d_CallI_3780 = erased
-- Once.CCC.Machine.SMCore.AbstractTrace
d_AbstractTrace_3782 :: ()
d_AbstractTrace_3782 = erased
-- Once.CCC.Machine.SMCore.cmp-opnd
d_cmp'45'opnd_3784 :: T_AbstractInstr_3694 -> Maybe T_ROpnd_784
d_cmp'45'opnd_3784 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         C_instr'45'ctrl_3714 v2
           -> case coe v2 of
                C_c'45'branch'45'reg_3610 v3 v4 v5
                  -> case coe v3 of
                       C_cd'45'cmp_838 v6 v7 v8
                         -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v8)
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.zfRoot
d_zfRoot_3800 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
d_zfRoot_3800 ~v0 ~v1 v2 = du_zfRoot_3800 v2
du_zfRoot_3800 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 -> Bool
du_zfRoot_3800 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.SigOp.Info.C_blockV_86 v2 v3 v4
           -> case coe v3 of
                MAlonzo.Code.Once.Arith.Type.C_NInt_8
                  -> case coe v4 of
                       MAlonzo.Code.Once.Arith.Machine.IR.C_aadd_24 v8 v9
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       MAlonzo.Code.Once.Arith.Machine.IR.C_asub_28 v8 v9
                         -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
                       _ -> coe v1
                _ -> coe v1
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.ZfWriter
d_ZfWriter_3802 a0 a1 = ()
data T_ZfWriter_3802 = C_zw_3814
-- Once.CCC.Machine.SMCore.FitAt
d_FitAt_3816 :: Bool -> Maybe T_ROpnd_784 -> ()
d_FitAt_3816 = erased
-- Once.CCC.Machine.SMCore.CmpFit
d_CmpFit_3824 :: Bool -> T_AbstractInstr_3694 -> ()
d_CmpFit_3824 = erased
-- Once.CCC.Machine.SMCore.CompUnit
d_CompUnit_3830 = ()
data T_CompUnit_3830
  = C_unit_3844 Integer [T_AbstractInstr_3694]
                [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
-- Once.CCC.Machine.SMCore.CompUnit.entry-budget
d_entry'45'budget_3838 :: T_CompUnit_3830 -> Integer
d_entry'45'budget_3838 v0
  = case coe v0 of
      C_unit_3844 v1 v2 v3 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.CompUnit.entry
d_entry_3840 :: T_CompUnit_3830 -> [T_AbstractInstr_3694]
d_entry_3840 v0
  = case coe v0 of
      C_unit_3844 v1 v2 v3 -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.CompUnit.blocks
d_blocks_3842 ::
  T_CompUnit_3830 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_blocks_3842 v0
  = case coe v0 of
      C_unit_3844 v1 v2 v3 -> coe v3
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.block-layout
d_block'45'layout_3846 ::
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 -> [T_AbstractInstr_3694]
d_block'45'layout_3846 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v1 v2
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       C_instr'45'ctrl_3714
                       (coe
                          C_c'45'entry_3612
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v1))
                          (coe v3)))
                    (coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32 (coe v4)
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe C_instr'45'ctrl_3714 (coe C_c'45'ret_3614 (coe v3)))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.blocks-layout
d_blocks'45'layout_3854 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> [T_AbstractInstr_3694]
d_blocks'45'layout_3854 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_block'45'layout_3846 (coe v1))
             (coe d_blocks'45'layout_3854 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.blocks-layout-++
d_blocks'45'layout'45''43''43'_3864 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_blocks'45'layout'45''43''43'_3864 = erased
-- Once.CCC.Machine.SMCore.link
d_link_3876 :: T_CompUnit_3830 -> [T_AbstractInstr_3694]
d_link_3876 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3840 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            C_instr'45'ctrl_3714
            (coe C_c'45'ret_3614 (coe d_entry'45'budget_3838 (coe v0))))
         (coe d_blocks'45'layout_3854 (coe d_blocks_3842 (coe v0))))
-- Once.CCC.Machine.SMCore.link-top
d_link'45'top_3880 :: T_CompUnit_3830 -> [T_AbstractInstr_3694]
d_link'45'top_3880 v0
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3840 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe C_instr'45'ctrl_3714 (coe C_c'45'leave_3620))
         (coe d_blocks'45'layout_3854 (coe d_blocks_3842 (coe v0))))
-- Once.CCC.Machine.SMCore.link-pre
d_link'45'pre_3884 ::
  T_CompUnit_3830 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer -> [T_AbstractInstr_3694]
d_link'45'pre_3884 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe d_entry_3840 (coe v0))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            C_instr'45'ctrl_3714
            (coe C_c'45'ret_3614 (coe d_entry'45'budget_3838 (coe v0))))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe d_blocks'45'layout_3854 (coe v1))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  C_instr'45'ctrl_3714
                  (coe
                     C_c'45'entry_3612
                     (coe MAlonzo.Code.Once.CCC.Label.C_e'45'thunk_24 (coe v2))
                     (coe v3)))
               (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Machine.SMCore.link-post
d_link'45'post_3894 ::
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> [T_AbstractInstr_3694]
d_link'45'post_3894 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe C_instr'45'ctrl_3714 (coe C_c'45'ret_3614 (coe v1)))
      (coe d_blocks'45'layout_3854 (coe v0))
-- Once.CCC.Machine.SMCore.link-block-split
d_link'45'block'45'split_3912 ::
  T_CompUnit_3830 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_AbstractInstr_3694] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_link'45'block'45'split_3912 = erased
-- Once.CCC.Machine.SMCore._.inner
d_inner_3932 ::
  T_CompUnit_3830 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  MAlonzo.Code.Once.CCC.Label.T_LabelId_6 ->
  Integer ->
  [T_AbstractInstr_3694] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_inner_3932 = erased
-- Once.CCC.Machine.SMCore.in-memory?
d_in'45'memory'63'_3940 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Bool
d_in'45'memory'63'_3940 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.in-memory-nofit
d_in'45'memory'45'nofit_3952 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_in'45'memory'45'nofit_3952 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame
d_clear'45'frame_4024 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny -> Integer -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_clear'45'frame_4024 v0 = coe d_clear'45'frame_1706 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame-aux
d_clear'45'frame'45'aux_4026 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clear'45'frame'45'aux_4026 ~v0 = du_clear'45'frame'45'aux_4026
du_clear'45'frame'45'aux_4026 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clear'45'frame'45'aux_4026 v0 v1 v2 v3 v4 v5 v6
  = coe du_clear'45'frame'45'aux_1700 v4 v5 v6
-- Once.CCC.Machine.SMCore.AbstractExec._.clear-frame-just
d_clear'45'frame'45'just_4028 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'frame'45'just_4028 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.clearBlock
d_clearBlock_4030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_clearBlock_4030 ~v0 = du_clearBlock_4030
du_clearBlock_4030 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  Integer ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_clearBlock_4030 = coe du_clearBlock_1822
-- Once.CCC.Machine.SMCore.AbstractExec._.clearBlock-aux
d_clearBlock'45'aux_4032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_clearBlock'45'aux_4032 ~v0 = du_clearBlock'45'aux_4032
du_clearBlock'45'aux_4032 ::
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_clearBlock'45'aux_4032 v0 v1 v2 v3
  = coe du_clearBlock'45'aux_1818 v2 v3
-- Once.CCC.Machine.SMCore.AbstractExec._.forgetHeapMem
d_forgetHeapMem_4034 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_forgetHeapMem_4034 ~v0 = du_forgetHeapMem_4034
du_forgetHeapMem_4034 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_forgetHeapMem_4034 = coe du_forgetHeapMem_1806
-- Once.CCC.Machine.SMCore.AbstractExec._.forgetHeapMem-aux
d_forgetHeapMem'45'aux_4036 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
d_forgetHeapMem'45'aux_4036 ~v0 = du_forgetHeapMem'45'aux_4036
du_forgetHeapMem'45'aux_4036 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 -> Maybe T_StoredValue_64
du_forgetHeapMem'45'aux_4036 v0 v1 v2 v3
  = coe du_forgetHeapMem'45'aux_1802 v2 v3
-- Once.CCC.Machine.SMCore.AbstractExec._.readHeapLoc
d_readHeapLoc_4038 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_readHeapLoc_4038 v0 v1 = coe d_heapMem_1068 v0 v1
-- Once.CCC.Machine.SMCore.AbstractExec._.readLoc
d_readLoc_4040 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_readLoc_4040 ~v0 = du_readLoc_4040
du_readLoc_4040 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_readLoc_4040 = coe du_readLoc_1650
-- Once.CCC.Machine.SMCore.AbstractExec._.readStackLoc
d_readStackLoc_4042 ::
  T_LocState_1044 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_readStackLoc_4042 v0 v1 v2 = coe d_stackMem_1066 v0 v1 v2
-- Once.CCC.Machine.SMCore.AbstractExec._.writeHeapMem
d_writeHeapMem_4044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_writeHeapMem_4044 ~v0 = du_writeHeapMem_4044
du_writeHeapMem_4044 ::
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_writeHeapMem_4044 = coe du_writeHeapMem_1788
-- Once.CCC.Machine.SMCore.AbstractExec._.writeHeapMem-aux
d_writeHeapMem'45'aux_4046 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeHeapMem'45'aux_4046 ~v0 = du_writeHeapMem'45'aux_4046
du_writeHeapMem'45'aux_4046 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeHeapMem'45'aux_4046 v0 v1 v2 v3 v4
  = coe du_writeHeapMem'45'aux_1782 v2 v3 v4
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc
d_writeLoc_4048 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044
d_writeLoc_4048 v0 = coe d_writeLoc_1848 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-halted
d_writeLoc'45'halted_4050 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'halted_4050 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-heapMem-stack
d_writeLoc'45'heapMem'45'stack_4052 ::
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'heapMem'45'stack_4052 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-preserves-other
d_writeLoc'45'preserves'45'other_4054 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other_4054 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-preserves-other-stack-aux
d_writeLoc'45'preserves'45'other'45'stack'45'aux_4056 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  T_LocState_1044 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'preserves'45'other'45'stack'45'aux_4056 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-read-same-stack
d_writeLoc'45'read'45'same'45'stack_4058 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'read'45'same'45'stack_4058 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-regs
d_writeLoc'45'regs_4060 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs_4060 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLoc-regs-commute
d_writeLoc'45'regs'45'commute_4062 ::
  T_LocState_1044 ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 ->
  T_Registers_128 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_writeLoc'45'regs'45'commute_4062 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLocToHeap
d_writeLocToHeap_4064 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1044
d_writeLocToHeap_4064 ~v0 = du_writeLocToHeap_4064
du_writeLocToHeap_4064 ::
  T_LocState_1044 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 -> T_LocState_1044
du_writeLocToHeap_4064 = coe du_writeLocToHeap_1840
-- Once.CCC.Machine.SMCore.AbstractExec._.writeLocToStack
d_writeLocToStack_4066 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 ->
  AgdaAny -> Integer -> T_StoredValue_64 -> T_LocState_1044
d_writeLocToStack_4066 v0 = coe d_writeLocToStack_1830 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeStackMem
d_writeStackMem_4068 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (AgdaAny -> Integer -> Maybe T_StoredValue_64) ->
  AgdaAny ->
  Integer ->
  T_StoredValue_64 -> AgdaAny -> Integer -> Maybe T_StoredValue_64
d_writeStackMem_4068 v0 = coe d_writeStackMem_1678 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.writeStackMem-aux
d_writeStackMem'45'aux_4070 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
d_writeStackMem'45'aux_4070 ~v0 = du_writeStackMem'45'aux_4070
du_writeStackMem'45'aux_4070 ::
  AgdaAny ->
  AgdaAny ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  T_StoredValue_64 -> Maybe T_StoredValue_64
du_writeStackMem'45'aux_4070 v0 v1 v2 v3 v4 v5 v6 v7
  = coe du_writeStackMem'45'aux_1670 v4 v5 v6 v7
-- Once.CCC.Machine.SMCore.AbstractExec._.after-arg
d_after'45'arg_4074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_StoredValue_64 -> Bool
d_after'45'arg_4074 v0 = coe d_after'45'arg_2858 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.ans-ok
d_ans'45'ok_4076 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_ans'45'ok_4076 v0 = coe d_ans'45'ok_2824 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec
d_exec_4078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Instr_2434 -> T_LocState_1044 -> T_LocState_1044
d_exec_4078 v0 = coe d_exec_2872 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-addr-at-resolved
d_exec'45'addr'45'at'45'resolved_4080 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'addr'45'at'45'resolved_4080 ~v0
  = du_exec'45'addr'45'at'45'resolved_4080
du_exec'45'addr'45'at'45'resolved_4080 ::
  T_AbstractReg_54 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'addr'45'at'45'resolved_4080
  = coe du_exec'45'addr'45'at'45'resolved_2670
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-addr-in-block
d_exec'45'addr'45'in'45'block_4082 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'addr'45'in'45'block_4082 ~v0
  = du_exec'45'addr'45'in'45'block_4082
du_exec'45'addr'45'in'45'block_4082 ::
  T_AbstractReg_54 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'addr'45'in'45'block_4082
  = coe du_exec'45'addr'45'in'45'block_2658
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-at-resolved
d_exec'45'load'45'at'45'resolved_4084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'at'45'resolved_4084 ~v0
  = du_exec'45'load'45'at'45'resolved_4084
du_exec'45'load'45'at'45'resolved_4084 ::
  Integer ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'at'45'resolved_4084
  = coe du_exec'45'load'45'at'45'resolved_2606
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-just
d_exec'45'load'45'just_4086 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_StoredValue_64 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'just_4086 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-nothing
d_exec'45'load'45'nothing_4088 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_LocState_1044 -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'nothing_4088 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-via-resolved
d_exec'45'load'45'via'45'resolved_4090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'via'45'resolved_4090 ~v0
  = du_exec'45'load'45'via'45'resolved_4090
du_exec'45'load'45'via'45'resolved_4090 ::
  T_AbstractReg_54 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'via'45'resolved_4090
  = coe du_exec'45'load'45'via'45'resolved_2522
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-load-with-value
d_exec'45'load'45'with'45'value_4092 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'load'45'with'45'value_4092 ~v0
  = du_exec'45'load'45'with'45'value_4092
du_exec'45'load'45'with'45'value_4092 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
du_exec'45'load'45'with'45'value_4092
  = coe du_exec'45'load'45'with'45'value_2510
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-at-resolved
d_exec'45'store'45'at'45'resolved_4094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'at'45'resolved_4094 v0
  = coe d_exec'45'store'45'at'45'resolved_2640 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-in-block
d_exec'45'store'45'in'45'block_4096 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'in'45'block_4096 v0
  = coe d_exec'45'store'45'in'45'block_2630 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.exec-store-via-resolved
d_exec'45'store'45'via'45'resolved_4098 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_exec'45'store'45'via'45'resolved_4098 v0
  = coe d_exec'45'store'45'via'45'resolved_2584 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.execList
d_execList_4100 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_Instr_2434] -> T_LocState_1044 -> T_LocState_1044
d_execList_4100 v0 = coe d_execList_2906 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.frame-gate
d_frame'45'gate_4102 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_frame'45'gate_4102 v0 = coe d_frame'45'gate_2730 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.gate-or
d_gate'45'or_4104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_gate'45'or_4104 v0 = coe d_gate'45'or_2780 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.heap-gate
d_heap'45'gate_4106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_heap'45'gate_4106 ~v0 = du_heap'45'gate_4106
du_heap'45'gate_4106 ::
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_heap'45'gate_4106 = coe du_heap'45'gate_2750
-- Once.CCC.Machine.SMCore.AbstractExec._.in-block?
d_in'45'block'63'_4108 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
d_in'45'block'63'_4108 ~v0 = du_in'45'block'63'_4108
du_in'45'block'63'_4108 ::
  (Integer -> Integer) ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 -> Bool
du_in'45'block'63'_4108 = coe du_in'45'block'63'_2622
-- Once.CCC.Machine.SMCore.AbstractExec._.in-window
d_in'45'window_4110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  AgdaAny -> Integer -> Bool
d_in'45'window_4110 v0 = coe d_in'45'window_2694 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.live-frames
d_live'45'frames_4112 ::
  T_AllocState_1430 -> [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14]
d_live'45'frames_4112 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
         (coe d_current'45'frame_1560 (coe v0))
         (coe d_frame'45'slots_1564 (coe v0)))
      (coe d_saved'45'frames_1562 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.live-size
d_live'45'size_4114 :: T_AllocState_1430 -> Integer -> Integer
d_live'45'size_4114 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_freed_1572 v0 v1) (coe (0 :: Integer))
      (coe d_block'45'size_1570 v0 v1)
-- Once.CCC.Machine.SMCore.AbstractExec._.range-ok
d_range'45'ok_4116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  Integer -> T_StoredValue_64 -> Bool
d_range'45'ok_4116 v0 = coe d_range'45'ok_2796 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-at
d_rec'45'at_4118 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'at_4118 ~v0 = du_rec'45'at_4118
du_rec'45'at_4118 ::
  Integer ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'at_4118 = coe du_rec'45'at_2720
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-forget
d_rec'45'forget_4120 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_rec'45'forget_4120 ~v0 = du_rec'45'forget_4120
du_rec'45'forget_4120 ::
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_rec'45'forget_4120 = coe du_rec'45'forget_2568
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-gate
d_rec'45'gate_4122 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_rec'45'gate_4122 ~v0 = du_rec'45'gate_4122
du_rec'45'gate_4122 ::
  T_AllocState_1430 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_rec'45'gate_4122 = coe du_rec'45'gate_2724
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-load
d_rec'45'load_4124 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_rec'45'load_4124 ~v0 = du_rec'45'load_4124
du_rec'45'load_4124 ::
  T_AbstractReg_54 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
du_rec'45'load_4124 = coe du_rec'45'load_2552
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-load-value
d_rec'45'load'45'value_4126 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1044 -> T_LocState_1044
d_rec'45'load'45'value_4126 ~v0 = du_rec'45'load'45'value_4126
du_rec'45'load'45'value_4126 ::
  T_AbstractReg_54 ->
  Maybe T_StoredValue_64 ->
  Bool -> T_LocState_1044 -> T_LocState_1044
du_rec'45'load'45'value_4126 = coe du_rec'45'load'45'value_2534
-- Once.CCC.Machine.SMCore.AbstractExec._.rec-store
d_rec'45'store_4128 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Bool -> T_StoredValue_64 -> T_LocState_1044 -> T_LocState_1044
d_rec'45'store_4128 v0 = coe d_rec'45'store_2594 (coe v0)
-- Once.CCC.Machine.SMCore.AbstractExec._.same-frame
d_same'45'frame_4130 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
d_same'45'frame_4130 ~v0 = du_same'45'frame_4130
du_same'45'frame_4130 ::
  () ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Bool -> Bool
du_same'45'frame_4130 v0 v1 v2 = coe du_same'45'frame_2854 v1 v2
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate
d_stack'45'gate_4132 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
d_stack'45'gate_4132 ~v0 = du_stack'45'gate_4132
du_stack'45'gate_4132 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12
du_stack'45'gate_4132 = coe du_stack'45'gate_2710
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate-or
d_stack'45'gate'45'or_4134 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_stack'45'gate'45'or_4134 ~v0 = du_stack'45'gate'45'or_4134
du_stack'45'gate'45'or_4134 ::
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_stack'45'gate'45'or_4134 v0 v1
  = coe du_stack'45'gate'45'or_2758 v0
-- Once.CCC.Machine.SMCore.AbstractExec._.stack-gate-true
d_stack'45'gate'45'true_4136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_stack'45'gate'45'true_4136 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-with-value
d_exec'45'load'45'from'45'slot'45'with'45'value_4138 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'load'45'from'45'slot'45'with'45'value_4138 ~v0 v1 v2 v3
  = du_exec'45'load'45'from'45'slot'45'with'45'value_4138 v1 v2 v3
du_exec'45'load'45'from'45'slot'45'with'45'value_4138 ::
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'load'45'from'45'slot'45'with'45'value_4138 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_exec'45'load'45'with'45'value_2510 (coe C_Output_58) v0 v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-with-value
d_exec'45'restore'45'input'45'with'45'value_4146 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'restore'45'input'45'with'45'value_4146 ~v0 v1 v2 v3
  = du_exec'45'restore'45'input'45'with'45'value_4146 v1 v2 v3
du_exec'45'restore'45'input'45'with'45'value_4146 ::
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_exec'45'restore'45'input'45'with'45'value_4146 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe du_exec'45'load'45'with'45'value_2510 (coe C_Input1_56) v0 v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-just
d_exec'45'load'45'from'45'slot'45'just_4160 ::
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'from'45'slot'45'just_4160 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-load-from-slot-nothing
d_exec'45'load'45'from'45'slot'45'nothing_4166 ::
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'load'45'from'45'slot'45'nothing_4166 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-just
d_exec'45'restore'45'input'45'just_4174 ::
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'restore'45'input'45'just_4174 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-restore-input-nothing
d_exec'45'restore'45'input'45'nothing_4180 ::
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'restore'45'input'45'nothing_4180 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.unit-storedvalue
d_unit'45'storedvalue_4182 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64
d_unit'45'storedvalue_4182 ~v0 = du_unit'45'storedvalue_4182
du_unit'45'storedvalue_4182 :: T_StoredValue_64
du_unit'45'storedvalue_4182
  = coe
      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.combine-typed
d_combine'45'typed_4188 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Maybe AgdaAny ->
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_combine'45'typed_4188 ~v0 ~v1 ~v2 v3 v4
  = du_combine'45'typed_4188 v3 v4
du_combine'45'typed_4188 ::
  Maybe AgdaAny ->
  Maybe AgdaAny -> Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_combine'45'typed_4188 v0 v1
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
d_readTyped'45'int_4194 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 -> Maybe Integer
d_readTyped'45'int_4194 ~v0 v1 = du_readTyped'45'int_4194 v1
du_readTyped'45'int_4194 :: Maybe T_StoredValue_64 -> Maybe Integer
du_readTyped'45'int_4194 v0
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
d_readTyped'45'float_4198 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe T_StoredValue_64 -> Maybe Integer
d_readTyped'45'float_4198 ~v0 v1 = du_readTyped'45'float_4198 v1
du_readTyped'45'float_4198 ::
  Maybe T_StoredValue_64 -> Maybe Integer
du_readTyped'45'float_4198 v0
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
d_readTyped'45'cell_4204 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 -> Maybe AgdaAny
d_readTyped'45'cell_4204 ~v0 ~v1 v2 v3 v4
  = du_readTyped'45'cell_4204 v2 v3 v4
du_readTyped'45'cell_4204 ::
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 -> Maybe AgdaAny
du_readTyped'45'cell_4204 v0 v1 v2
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
d_readTyped'45'pair_4240 ::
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
d_readTyped'45'pair_4240 ~v0 ~v1 ~v2 v3 v4 v5 v6 v7 v8
  = du_readTyped'45'pair_4240 v3 v4 v5 v6 v7 v8
du_readTyped'45'pair_4240 ::
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  (T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_readTyped'45'pair_4240 v0 v1 v2 v3 v4 v5
  = coe
      du_combine'45'typed_4188
      (coe du_readTyped'45'cell_4204 (coe v0) (coe v2) (coe v4))
      (coe du_readTyped'45'cell_4204 (coe v1) (coe v3) (coe v5))
-- Once.CCC.Machine.SMCore.AbstractExec.readReg-typed
d_readReg'45'typed_4256 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_StoredValue_64 -> Maybe AgdaAny
d_readReg'45'typed_4256 ~v0 v1 v2 = du_readReg'45'typed_4256 v1 v2
du_readReg'45'typed_4256 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_StoredValue_64 -> Maybe AgdaAny
du_readReg'45'typed_4256 v0 v1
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
d_readTyped'45'sum_4266 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
d_readTyped'45'sum_4266 ~v0 ~v1 ~v2 v3 v4 v5 v6
  = du_readTyped'45'sum_4266 v3 v4 v5 v6
du_readTyped'45'sum_4266 ::
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  (Maybe T_StoredValue_64 -> Maybe AgdaAny) ->
  Maybe T_StoredValue_64 ->
  Maybe T_StoredValue_64 ->
  Maybe MAlonzo.Code.Data.Sum.Base.T__'8846'__30
du_readTyped'45'sum_4266 v0 v1 v2 v3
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
d_tsize_4310 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
d_tsize_4310 ~v0 v1 = du_tsize_4310 v1
du_tsize_4310 :: MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
du_tsize_4310 v0
  = let v1 = 1 :: Integer in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe (0 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe (0 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v2 v3
           -> coe
                addInt (coe du_tsize_4310 (coe v2)) (coe du_tsize_4310 (coe v3))
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v2 v3
           -> coe
                addInt (coe (1 :: Integer))
                (coe
                   MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                   (coe du_tsize_4310 (coe v2)) (coe du_tsize_4310 (coe v3)))
         MAlonzo.Code.Once.Spec.Type.C_Int_32 -> coe (1 :: Integer)
         MAlonzo.Code.Once.Spec.Type.C_Float_34 -> coe (1 :: Integer)
         _ -> coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.readTyped
d_readTyped_4322 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> Maybe AgdaAny
d_readTyped_4322 ~v0 v1 v2 v3 = du_readTyped_4322 v1 v2 v3
du_readTyped_4322 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> Maybe AgdaAny
du_readTyped_4322 v0 v1 v2
  = let v3 = coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_Unit_18
           -> coe
                MAlonzo.Code.Agda.Builtin.Maybe.C_just_16
                (coe MAlonzo.Code.Agda.Builtin.Unit.C_tt_8)
         MAlonzo.Code.Once.Spec.Type.C__'42'__22 v4 v5
           -> coe
                du_combine'45'typed_4188
                (coe du_readTyped_4322 (coe v4) (coe v1) (coe v2))
                (coe
                   du_readTyped_4322 (coe v5)
                   (coe du_offsetLoc_90 (coe v1) (coe du_tsize_4310 (coe v4)))
                   (coe v2))
         MAlonzo.Code.Once.Spec.Type.C__'43'__24 v4 v5
           -> coe
                du_readTyped'45'sum_4266
                (coe
                   (\ v6 ->
                      coe
                        du_readTyped_4322 (coe v4) (coe du_sucLoc_80 (coe v1)) (coe v2)))
                (coe
                   (\ v6 ->
                      coe
                        du_readTyped_4322 (coe v5) (coe du_sucLoc_80 (coe v1)) (coe v2)))
                (coe du_readLoc_1650 (coe v2) (coe v1))
                (coe du_readLoc_1650 (coe v2) (coe du_sucLoc_80 (coe v1)))
         MAlonzo.Code.Once.Spec.Type.C_Int_32
           -> coe
                du_readTyped'45'int_4194 (coe du_readLoc_1650 (coe v2) (coe v1))
         MAlonzo.Code.Once.Spec.Type.C_Float_34
           -> coe
                du_readTyped'45'float_4198 (coe du_readLoc_1650 (coe v2) (coe v1))
         _ -> coe v3)
-- Once.CCC.Machine.SMCore.AbstractExec.zero-word
d_zero'45'word_4360 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64
d_zero'45'word_4360 ~v0 = du_zero'45'word_4360
du_zero'45'word_4360 :: T_StoredValue_64
du_zero'45'word_4360
  = coe
      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.writeZeros
d_writeZeros_4362 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_writeZeros_4362 v0 v1 v2 v3
  = case coe v1 of
      0 -> coe v3
      _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
           coe
             (coe
                d_writeZeros_4362 (coe v0) (coe v4) (coe du_sucLoc_80 (coe v2))
                (coe
                   d_writeLoc_1848 (coe v0) (coe v3) (coe v2)
                   (coe du_zero'45'word_4360)))
-- Once.CCC.Machine.SMCore.AbstractExec.writeTyped
d_writeTyped_4376 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> T_LocState_1044
d_writeTyped_4376 v0 v1 v2 v3 v4
  = case coe v1 of
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v4
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v5 v6
        -> case coe v2 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
               -> coe
                    d_writeTyped_4376 (coe v0) (coe v6) (coe v8)
                    (coe du_offsetLoc_90 (coe v3) (coe du_tsize_4310 (coe v5)))
                    (coe
                       d_writeTyped_4376 (coe v0) (coe v5) (coe v7) (coe v3) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v5 v6
        -> case coe v2 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v7
               -> coe
                    d_writeZeros_4362 (coe v0)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4310 (coe v5)) (coe du_tsize_4310 (coe v6)))
                       (coe du_tsize_4310 (coe v5)))
                    (coe
                       du_offsetLoc_90 (coe v3)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4310 (coe v5))))
                    (coe
                       d_writeTyped_4376 (coe v0) (coe v5) (coe v7)
                       (coe du_sucLoc_80 (coe v3))
                       (coe
                          d_writeLoc_1848 (coe v0) (coe v4) (coe v3)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer)))))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v7
               -> coe
                    d_writeZeros_4362 (coe v0)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4310 (coe v5)) (coe du_tsize_4310 (coe v6)))
                       (coe du_tsize_4310 (coe v6)))
                    (coe
                       du_offsetLoc_90 (coe v3)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4310 (coe v6))))
                    (coe
                       d_writeTyped_4376 (coe v0) (coe v6) (coe v7)
                       (coe du_sucLoc_80 (coe v3))
                       (coe
                          d_writeLoc_1848 (coe v0) (coe v4) (coe v3)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer)))))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C_Int_32
        -> coe
             d_writeLoc_1848 (coe v0) (coe v4) (coe v3)
             (coe
                C_SV'45'Lit_74 (coe v1)
                (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe v2))
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             d_writeLoc_1848 (coe v0) (coe v4) (coe v3)
             (coe
                C_SV'45'Lit_74 (coe v1)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v2))
      _ -> coe v4
-- Once.CCC.Machine.SMCore.AbstractExec.PlainWord
d_PlainWord_4430 a0 a1 = ()
data T_PlainWord_4430 = C_pw'45'lit_4438 | C_pw'45'tag_4442
-- Once.CCC.Machine.SMCore.AbstractExec.zeros-keeps
d_zeros'45'keeps_4458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 -> ()) ->
  (T_LocState_1044 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4430 -> AgdaAny -> AgdaAny) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> AgdaAny -> AgdaAny
d_zeros'45'keeps_4458 v0 ~v1 v2 v3 v4 v5 v6
  = du_zeros'45'keeps_4458 v0 v2 v3 v4 v5 v6
du_zeros'45'keeps_4458 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4430 -> AgdaAny -> AgdaAny) ->
  Integer ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> AgdaAny -> AgdaAny
du_zeros'45'keeps_4458 v0 v1 v2 v3 v4 v5
  = case coe v2 of
      0 -> coe v5
      _ -> let v6 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                du_zeros'45'keeps_4458 (coe v0) (coe v1) (coe v6)
                (coe du_sucLoc_80 (coe v3))
                (coe
                   d_writeLoc_1848 (coe v0) (coe v4) (coe v3)
                   (coe
                      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26)
                      (coe (0 :: Integer))))
                (coe
                   v1 v4 v3
                   (coe
                      C_SV'45'Lit_74 (coe MAlonzo.Code.Once.Spec.Type.C_Int_32)
                      (coe MAlonzo.Code.Once.Type.C_fits'45'int_26) (coe (0 :: Integer)))
                   (coe C_pw'45'lit_4438) v5))
-- Once.CCC.Machine.SMCore.AbstractExec.writeTyped-keeps
d_writeTyped'45'keeps_4498 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 -> ()) ->
  (T_LocState_1044 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4430 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> AgdaAny -> AgdaAny
d_writeTyped'45'keeps_4498 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_writeTyped'45'keeps_4498 v0 v2 v3 v4 v5 v6 v7
du_writeTyped'45'keeps_4498 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4430 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  AgdaAny ->
  MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_LocState_1044 -> AgdaAny -> AgdaAny
du_writeTyped'45'keeps_4498 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      MAlonzo.Code.Once.Spec.Type.C_var_16 v7 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Unit_18 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C_Void_20 -> coe v6
      MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v9 v10
               -> coe
                    du_writeTyped'45'keeps_4498 (coe v0) (coe v1) (coe v8) (coe v10)
                    (coe du_offsetLoc_90 (coe v4) (coe du_tsize_4310 (coe v7)))
                    (coe
                       d_writeTyped_4376 (coe v0) (coe v7) (coe v9) (coe v4) (coe v5))
                    (coe
                       du_writeTyped'45'keeps_4498 (coe v0) (coe v1) (coe v7) (coe v9)
                       (coe v4) (coe v5) (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
        -> case coe v3 of
             MAlonzo.Code.Data.Sum.Base.C_inj'8321'_38 v9
               -> coe
                    du_zeros'45'keeps_4458 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4310 (coe v7)) (coe du_tsize_4310 (coe v8)))
                       (coe du_tsize_4310 (coe v7)))
                    (coe
                       du_offsetLoc_90 (coe v4)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4310 (coe v7))))
                    (coe
                       d_writeTyped_4376 (coe v0) (coe v7) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1848 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer)))))
                    (coe
                       du_writeTyped'45'keeps_4498 (coe v0) (coe v1) (coe v7) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1848 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer))))
                       (coe
                          v1 v5 v4 (coe C_SV'45'Tag_70 (coe (0 :: Integer)))
                          (coe C_pw'45'tag_4442) v6))
             MAlonzo.Code.Data.Sum.Base.C_inj'8322'_42 v9
               -> coe
                    du_zeros'45'keeps_4458 (coe v0) (coe v1)
                    (coe
                       MAlonzo.Code.Agda.Builtin.Nat.d__'45'__22
                       (MAlonzo.Code.Data.Nat.Base.d__'8852'__208
                          (coe du_tsize_4310 (coe v7)) (coe du_tsize_4310 (coe v8)))
                       (coe du_tsize_4310 (coe v8)))
                    (coe
                       du_offsetLoc_90 (coe v4)
                       (coe addInt (coe (1 :: Integer)) (coe du_tsize_4310 (coe v8))))
                    (coe
                       d_writeTyped_4376 (coe v0) (coe v8) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1848 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer)))))
                    (coe
                       du_writeTyped'45'keeps_4498 (coe v0) (coe v1) (coe v8) (coe v9)
                       (coe du_sucLoc_80 (coe v4))
                       (coe
                          d_writeLoc_1848 (coe v0) (coe v5) (coe v4)
                          (coe C_SV'45'Tag_70 (coe (1 :: Integer))))
                       (coe
                          v1 v5 v4 (coe C_SV'45'Tag_70 (coe (1 :: Integer)))
                          (coe C_pw'45'tag_4442) v6))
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
             (coe C_pw'45'lit_4438) v6
      MAlonzo.Code.Once.Spec.Type.C_Float_34
        -> coe
             v1 v5 v4
             (coe
                C_SV'45'Lit_74 (coe v2)
                (coe MAlonzo.Code.Once.Type.C_fits'45'float_28) (coe v3))
             (coe C_pw'45'lit_4438) v6
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.structured-pure-sigop-output
d_structured'45'pure'45'sigop'45'output_4650 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> T_StoredValue_64
d_structured'45'pure'45'sigop'45'output_4650 ~v0 ~v1 ~v2 ~v3 v4
  = du_structured'45'pure'45'sigop'45'output_4650 v4
du_structured'45'pure'45'sigop'45'output_4650 ::
  T_LocState_1044 -> T_StoredValue_64
du_structured'45'pure'45'sigop'45'output_4650 v0
  = coe du_readReg_172 (coe d_regs_1064 (coe v0)) (coe C_Output_58)
-- Once.CCC.Machine.SMCore.AbstractExec.decode-at
d_decode'45'at_4658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  T_StoredValue_64 -> T_LocState_1044 -> Maybe AgdaAny
d_decode'45'at_4658 ~v0 v1 v2 v3 v4
  = du_decode'45'at_4658 v1 v2 v3 v4
du_decode'45'at_4658 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 ->
  T_StoredValue_64 -> T_LocState_1044 -> Maybe AgdaAny
du_decode'45'at_4658 v0 v1 v2 v3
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
                         -> coe du_readTyped_4322 (coe v0) (coe v11) (coe v3)
                       _ -> coe v4
                _ -> coe v4
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v7 v8
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v9 v10
                  -> case coe v2 of
                       C_SV'45'Ptr_68 v11
                         -> coe du_readTyped_4322 (coe v0) (coe v11) (coe v3)
                       _ -> coe v4
                _ -> coe v4
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.events-at-arg
d_events'45'at'45'arg_4680 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_events'45'at'45'arg_4680 ~v0 v1 ~v2 v3 v4
  = du_events'45'at'45'arg_4680 v1 v3 v4
du_events'45'at'45'arg_4680 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_events'45'at'45'arg_4680 v0 v1 v2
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
d_machine'45'events_4694 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_machine'45'events_4694 ~v0 v1 ~v2 v3 v4
  = du_machine'45'events_4694 v1 v3 v4
du_machine'45'events_4694 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_machine'45'events_4694 v0 v1 v2
  = coe
      du_events'45'at'45'arg_4680 (coe v0) (coe v1)
      (coe
         du_decode'45'at_4658 (coe v0)
         (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v1))
         (coe du_readReg_172 (coe d_regs_1064 (coe v2)) (coe C_Input1_56))
         (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-ans-at
d_call'45'sigop'45'ans'45'at_4706 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Data.List.Relation.Unary.Any.T_Any_34 ->
  Maybe AgdaAny -> T_StoredValue_64
d_call'45'sigop'45'ans'45'at_4706 v0 v1 v2 v3 v4 v5 v6 v7
  = case coe v7 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
        -> coe
             C_SV'45'Lit_74 (coe v2) (coe v5)
             (coe
                MAlonzo.Code.Once.IR.Semantics.Boundary.du_atTarget_62
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230 (coe v0))
                (coe v2)
                (coe
                   MAlonzo.Code.Once.IR.Semantics.Trace.d_answer_208
                   (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_176 (coe v0))
                   (d_ev'45'log_1072 (coe v4))
                   (coe
                      MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
                      (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)) (coe v1)
                      (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3)) (coe v2))
                   v6 v8))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_unit'45'storedvalue_4182
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-ans
d_call'45'sigop'45'ans_4736 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  T_StoredValue_64
d_call'45'sigop'45'ans_4736 v0 v1 v2 v3 v4 v5 v6
  = case coe v6 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v7 v8
        -> if coe v7
             then case coe v8 of
                    MAlonzo.Code.Relation.Nullary.Reflects.C_of'696'_22 v9
                      -> coe
                           d_call'45'sigop'45'ans'45'at_4706 (coe v0) (coe v1) (coe v2)
                           (coe v3) (coe v4) (coe v5) (coe v9)
                           (coe
                              du_decode'45'at_4658 (coe v1)
                              (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3))
                              (coe du_readReg_172 (coe d_regs_1064 (coe v4)) (coe C_Input1_56))
                              (coe v4))
                    _ -> MAlonzo.RTE.mazUnreachableError
             else coe seq (coe v8) (coe du_unit'45'storedvalue_4182)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-dec
d_call'45'sigop'45'dec_4758 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20
d_call'45'sigop'45'dec_4758 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Once.Contract.d__'8712'K'63'__106
      (MAlonzo.Code.Once.IR.Semantics.Trace.d_callKey_180
         (coe
            MAlonzo.Code.Once.IR.Semantics.Trace.C_callOp_76
            (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)) (coe v1)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v3)) (coe v2)))
      (MAlonzo.Code.Once.IR.Semantics.Trace.d_calls_196
         (coe
            MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_176 (coe v0)))
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-val
d_call'45'sigop'45'val_4770 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 -> T_StoredValue_64
d_call'45'sigop'45'val_4770 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             d_call'45'sigop'45'ans_4736 (coe v0) (coe v1) (coe v2) (coe v3)
             (coe v4) (coe v6)
             (coe
                d_call'45'sigop'45'dec_4758 (coe v0) (coe v1) (coe v2) (coe v3))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_readReg_172 (coe d_regs_1064 (coe v4)) (coe C_Output_58)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-sigop-output
d_call'45'sigop'45'output_4786 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> T_StoredValue_64
d_call'45'sigop'45'output_4786 v0 v1 v2 v3 v4
  = coe
      d_call'45'sigop'45'val_4770 (coe v0) (coe v1) (coe v2) (coe v3)
      (coe v4)
      (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-output
d_pure'45'sigop'45'output_4798 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> T_StoredValue_64
d_pure'45'sigop'45'output_4798 v0 v1 v2 v3 v4
  = coe
      d_pure'45'sigop'45'out'45'aux_4828 (coe v0) (coe v1) (coe v2)
      (coe v3) (coe v4)
      (coe MAlonzo.Code.Once.Type.d_fits'45'in'45'reg'63'_32 (coe v2))
      (coe
         du_sv'45'as'45'loc_2398
         (coe du_readReg_172 (coe d_regs_1064 (coe v4)) (coe C_Input1_56)))
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-out-val
d_pure'45'sigop'45'out'45'val_4804 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe AgdaAny -> T_StoredValue_64
d_pure'45'sigop'45'out'45'val_4804 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
        -> coe
             du_res'45'sv_4808 (coe v2) (coe v4)
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_226 (coe v0)) v3
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                   (coe v0))
                v6)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_unit'45'storedvalue_4182
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.res-sv
d_res'45'sv_4808 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
d_res'45'sv_4808 ~v0 v1 v2 v3 = du_res'45'sv_4808 v1 v2 v3
du_res'45'sv_4808 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  MAlonzo.Code.Once.Res.T_Res_6 -> T_StoredValue_64
du_res'45'sv_4808 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe du_unit'45'storedvalue_4182
      MAlonzo.Code.Once.Res.C_returns_12 v3
        -> coe C_SV'45'Lit_74 (coe v0) (coe v1) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.pure-sigop-out-aux
d_pure'45'sigop'45'out'45'aux_4828 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  Maybe MAlonzo.Code.Once.Type.T_FitsInReg_24 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  T_StoredValue_64
d_pure'45'sigop'45'out'45'aux_4828 v0 v1 v2 v3 v4 v5 v6
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
        -> case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> coe
                    d_pure'45'sigop'45'out'45'val_4804 (coe v0) (coe v1) (coe v2)
                    (coe v3) (coe v7)
                    (coe du_readTyped_4322 (coe v1) (coe v8) (coe v4))
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
               -> coe
                    d_pure'45'sigop'45'out'45'val_4804 (coe v0) (coe v1) (coe v2)
                    (coe v3) (coe v7)
                    (coe
                       du_readReg'45'typed_4256 (coe v1)
                       (coe du_readReg_172 (coe d_regs_1064 (coe v4)) (coe C_Input1_56)))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe du_structured'45'pure'45'sigop'45'output_4650 (coe v4)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-output-of
d_exec'45'sigop'45'output'45'of_4864 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> T_StoredValue_64
d_exec'45'sigop'45'output'45'of_4864 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             d_pure'45'sigop'45'output_4798 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe du_unit'45'storedvalue_4182
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe du_unit'45'storedvalue_4182
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             d_call'45'sigop'45'output_4786 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-events-of
d_sigop'45'events'45'of_4878 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_sigop'45'events'45'of_4878 ~v0 v1 ~v2 v3 v4 v5
  = du_sigop'45'events'45'of_4878 v1 v3 v4 v5
du_sigop'45'events'45'of_4878 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_sigop'45'events'45'of_4878 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe du_machine'45'events_4694 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe du_machine'45'events_4694 (coe v0) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe du_machine'45'events_4694 (coe v0) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-events
d_sigop'45'events_4896 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
d_sigop'45'events_4896 ~v0 v1 ~v2 v3 v4
  = du_sigop'45'events_4896 v1 v3 v4
du_sigop'45'events_4896 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  [MAlonzo.Code.Once.IR.Semantics.Event.T_SigOpEvent_58]
du_sigop'45'events_4896 v0 v1 v2
  = coe
      du_sigop'45'events'45'of_4878 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-output
d_exec'45'sigop'45'output_4906 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> T_StoredValue_64
d_exec'45'sigop'45'output_4906 v0 v1 v2 v3 v4
  = coe
      d_exec'45'sigop'45'output'45'of_4864 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v3)) (coe v3)
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.unread?
d_unread'63'_4914 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> Maybe AgdaAny -> Bool
d_unread'63'_4914 ~v0 ~v1 v2 = du_unread'63'_4914 v2
du_unread'63'_4914 :: Maybe AgdaAny -> Bool
du_unread'63'_4914 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-faults-of
d_exec'45'sigop'45'faults'45'of_4920 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
d_exec'45'sigop'45'faults'45'of_4920 ~v0 v1 ~v2 v3 v4 v5
  = du_exec'45'sigop'45'faults'45'of_4920 v1 v3 v4 v5
du_exec'45'sigop'45'faults'45'of_4920 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
du_exec'45'sigop'45'faults'45'of_4920 v0 v1 v2 v3
  = coe
      seq (coe v1)
      (coe
         du_unread'63'_4914
         (coe
            du_decode'45'at_4658 (coe v0)
            (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v2))
            (coe du_readReg_172 (coe d_regs_1064 (coe v3)) (coe C_Input1_56))
            (coe v3)))
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-faults
d_exec'45'sigop'45'faults_4942 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
d_exec'45'sigop'45'faults_4942 ~v0 v1 ~v2 v3 v4
  = du_exec'45'sigop'45'faults_4942 v1 v3 v4
du_exec'45'sigop'45'faults_4942 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
du_exec'45'sigop'45'faults_4942 v0 v1 v2
  = coe
      du_exec'45'sigop'45'faults'45'of_4920 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-halts-of
d_exec'45'sigop'45'halts'45'of_4952 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
d_exec'45'sigop'45'halts'45'of_4952 ~v0 v1 ~v2 v3 v4 v5
  = du_exec'45'sigop'45'halts'45'of_4952 v1 v3 v4 v5
du_exec'45'sigop'45'halts'45'of_4952 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
du_exec'45'sigop'45'halts'45'of_4952 v0 v1 v2 v3
  = case coe v1 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             du_exec'45'sigop'45'faults'45'of_4920 (coe v0) (coe v1) (coe v2)
             (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe
             du_exec'45'sigop'45'faults'45'of_4920 (coe v0)
             (coe MAlonzo.Code.Once.SigOp.Info.C_Emits_64) (coe v2) (coe v3)
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             du_exec'45'sigop'45'faults'45'of_4920 (coe v0) (coe v1) (coe v2)
             (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-sigop-halts
d_exec'45'sigop'45'halts_4972 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
d_exec'45'sigop'45'halts_4972 ~v0 v1 ~v2 v3 v4
  = du_exec'45'sigop'45'halts_4972 v1 v3 v4
du_exec'45'sigop'45'halts_4972 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
du_exec'45'sigop'45'halts_4972 v0 v1 v2
  = coe
      du_exec'45'sigop'45'halts'45'of_4952 (coe v0)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v1)) (coe v1)
      (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.res-just
d_res'45'just_4980 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () -> MAlonzo.Code.Once.Res.T_Res_6 -> Maybe AgdaAny
d_res'45'just_4980 ~v0 ~v1 v2 = du_res'45'just_4980 v2
du_res'45'just_4980 ::
  MAlonzo.Code.Once.Res.T_Res_6 -> Maybe AgdaAny
du_res'45'just_4980 v0
  = case coe v0 of
      MAlonzo.Code.Once.Res.C_stopped_10
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.Res.C_returns_12 v1
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.call-ans-at
d_call'45'ans'45'at_4990 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe AgdaAny -> Maybe AgdaAny
d_call'45'ans'45'at_4990 v0 v1 v2 v3 v4 v5 v6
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
                                        MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                                        (coe v0))
                                     (coe v2)
                                     (coe
                                        MAlonzo.Code.Once.IR.Semantics.Trace.d_answer_208
                                        (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'interp_176
                                           (coe v0))
                                        (d_ev'45'log_1072 (coe v4))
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
d_pure'45'ans'45'at_5018 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  Maybe AgdaAny -> Maybe AgdaAny
d_pure'45'ans'45'at_5018 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe
             du_res'45'just_4980
             (coe
                MAlonzo.Code.Once.SigOp.Info.d_semM_206 v1 v2
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'ffi_226 (coe v0)) v3
                (MAlonzo.Code.Once.CCC.FrameSemantics.d_fs'45'numerics_230
                   (coe v0))
                v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-answer-of
d_sigop'45'answer'45'of_5030 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_EffectShape_58 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Maybe AgdaAny
d_sigop'45'answer'45'of_5030 v0 v1 v2 v3 v4 v5
  = case coe v3 of
      MAlonzo.Code.Once.SigOp.Info.C_Pure_62
        -> coe
             d_pure'45'ans'45'at_5018 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe
                du_decode'45'at_4658 (coe v1)
                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4))
                (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe C_Input1_56))
                (coe v5))
      MAlonzo.Code.Once.SigOp.Info.C_Emits_64
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.SigOp.Info.C_Halts_66
        -> coe MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
      MAlonzo.Code.Once.SigOp.Info.C_Answers_68
        -> coe
             d_call'45'ans'45'at_4990 (coe v0) (coe v1) (coe v2) (coe v4)
             (coe v5)
             (coe
                d_call'45'sigop'45'dec_4758 (coe v0) (coe v1) (coe v2) (coe v4))
             (coe
                du_decode'45'at_4658 (coe v1)
                (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4))
                (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe C_Input1_56))
                (coe v5))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-answer
d_sigop'45'answer_5044 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Maybe AgdaAny
d_sigop'45'answer_5044 v0 v1 v2 v3 v4
  = coe
      d_sigop'45'answer'45'of_5030 (coe v0) (coe v1) (coe v2)
      (coe MAlonzo.Code.Once.SigOp.Info.du_effect_216 (coe v3)) (coe v3)
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-at
d_sigop'45'store'45'at_5052 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> T_LocState_1044 -> T_LocState_1044
d_sigop'45'store'45'at_5052 v0 v1 v2 v3 v4 v5
  = if coe v2
      then case coe v3 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v6
               -> case coe v4 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v7
                      -> coe
                           d_writeTyped_4376 (coe v0) (coe v1) (coe v7) (coe v6) (coe v5)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v5
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v5
-- Once.CCC.Machine.SMCore.AbstractExec.arg-words
d_arg'45'words_5072 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Integer
d_arg'45'words_5072 ~v0 v1 v2 = du_arg'45'words_5072 v1 v2
du_arg'45'words_5072 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Integer
du_arg'45'words_5072 v0 v1
  = let v2 = 0 :: Integer in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.Spec.Type.C_b'45''42'_106 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'42'__22 v7 v8
                  -> coe du_tsize_4310 (coe v0)
                _ -> coe v2
         MAlonzo.Code.Once.Spec.Type.C_b'45''43'_112 v5 v6
           -> case coe v0 of
                MAlonzo.Code.Once.Spec.Type.C__'43'__24 v7 v8
                  -> coe du_tsize_4310 (coe v0)
                _ -> coe v2
         _ -> coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.ans-words
d_ans'45'words_5078 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
d_ans'45'words_5078 ~v0 v1 = du_ans'45'words_5078 v1
du_ans'45'words_5078 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> Integer
du_ans'45'words_5078 v0
  = coe
      MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
      (coe d_in'45'memory'63'_3940 (coe v0)) (coe du_tsize_4310 (coe v0))
      (coe (0 :: Integer))
-- Once.CCC.Machine.SMCore.AbstractExec.ans-had
d_ans'45'had_5084 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> Bool
d_ans'45'had_5084 ~v0 ~v1 v2 v3 v4 = du_ans'45'had_5084 v2 v3 v4
du_ans'45'had_5084 ::
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> Bool
du_ans'45'had_5084 v0 v1 v2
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
d_ans'45'had'45'reg_5094 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ans'45'had'45'reg_5094 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.ans-had-just
d_ans'45'had'45'just_5104 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  AgdaAny -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_ans'45'had'45'just_5104 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-regs-ok
d_sigop'45'regs'45'ok_5106 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LocState_1044 -> Bool
d_sigop'45'regs'45'ok_5106 ~v0 v1 v2
  = du_sigop'45'regs'45'ok_5106 v1 v2
du_sigop'45'regs'45'ok_5106 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 -> T_LocState_1044 -> Bool
du_sigop'45'regs'45'ok_5106 v0 v1
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_reg'45'ok_202 (coe d_regs_1064 (coe v1)) (coe C_Input1_56))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8744'__30
         (coe
            MAlonzo.Code.Data.Bool.Base.d_not_22
            (coe d_in'45'memory'63'_3940 (coe v0)))
         (coe
            du_reg'45'ok_202 (coe d_regs_1064 (coe v1)) (coe C_Output_58)))
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-gate
d_sigop'45'gate_5116 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> Bool
d_sigop'45'gate_5116 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe du_sigop'45'regs'45'ok_5106 (coe v2) (coe v5))
      (coe
         MAlonzo.Code.Data.Bool.Base.d__'8743'__24
         (coe
            d_range'45'ok_2796 (coe v0)
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                  (coe d_current'45'frame_1560 (coe v3))
                  (coe d_frame'45'slots_1564 (coe v3)))
               (coe d_saved'45'frames_1562 (coe v3)))
            (coe
               du_arg'45'words_5072 (coe v1)
               (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4)))
            (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe C_Input1_56)))
         (coe
            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
            (coe
               d_ans'45'ok_2824 (coe v0)
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                     (coe d_current'45'frame_1560 (coe v3))
                     (coe d_frame'45'slots_1564 (coe v3)))
                  (coe d_saved'45'frames_1562 (coe v3)))
               (coe du_ans'45'words_5078 (coe v2))
               (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe C_Output_58)))
            (coe
               MAlonzo.Code.Data.Bool.Base.d__'8743'__24
               (coe
                  MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                  (coe
                     MAlonzo.Code.Data.Bool.Base.d_not_22
                     (coe d_in'45'memory'63'_3940 (coe v2)))
                  (coe
                     d_after'45'arg_2858 (coe v0)
                     (coe
                        du_arg'45'words_5072 (coe v1)
                        (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v4)))
                     (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe C_Input1_56))
                     (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe C_Output_58))))
               (coe
                  du_ans'45'had_5084 (coe d_in'45'memory'63'_3940 (coe v2))
                  (coe
                     du_sv'45'as'45'loc_2398
                     (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe C_Output_58)))
                  (coe
                     d_sigop'45'answer_5044 (coe v0) (coe v1) (coe v2) (coe v4)
                     (coe v5))))))
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store
d_sigop'45'store_5132 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> T_LocState_1044
d_sigop'45'store_5132 v0 v1 v2 v3 v4
  = coe
      d_sigop'45'store'45'at_5052 (coe v0) (coe v2)
      (coe d_in'45'memory'63'_3940 (coe v2))
      (coe
         du_sv'45'as'45'loc_2398
         (coe du_readReg_172 (coe d_regs_1064 (coe v4)) (coe C_Output_58)))
      (coe
         d_sigop'45'answer_5044 (coe v0) (coe v1) (coe v2) (coe v3)
         (coe v4))
      (coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-keeps
d_sigop'45'store'45'keeps_5156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 -> ()) ->
  (T_LocState_1044 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4430 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> AgdaAny -> AgdaAny
d_sigop'45'store'45'keeps_5156 v0 ~v1 v2 v3 v4 v5 v6 v7
  = du_sigop'45'store'45'keeps_5156 v0 v2 v3 v4 v5 v6 v7
du_sigop'45'store'45'keeps_5156 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4430 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 -> AgdaAny -> AgdaAny
du_sigop'45'store'45'keeps_5156 v0 v1 v2 v3 v4 v5 v6
  = coe
      du_go_5180 (coe v0) (coe v1) (coe v3) (coe v5) (coe v6)
      (coe d_in'45'memory'63'_3940 (coe v3))
      (coe
         du_sv'45'as'45'loc_2398
         (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe C_Output_58)))
      (coe
         d_sigop'45'answer_5044 (coe v0) (coe v2) (coe v3) (coe v4)
         (coe v5))
-- Once.CCC.Machine.SMCore.AbstractExec._.go
d_go_5180 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 -> ()) ->
  (T_LocState_1044 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4430 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  AgdaAny ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> AgdaAny
d_go_5180 v0 ~v1 v2 ~v3 v4 ~v5 v6 v7 v8 v9 v10
  = du_go_5180 v0 v2 v4 v6 v7 v8 v9 v10
du_go_5180 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 ->
   MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
   T_StoredValue_64 -> T_PlainWord_4430 -> AgdaAny -> AgdaAny) ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  T_LocState_1044 ->
  AgdaAny ->
  Bool ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe AgdaAny -> AgdaAny
du_go_5180 v0 v1 v2 v3 v4 v5 v6 v7
  = if coe v5
      then case coe v6 of
             MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v8
               -> case coe v7 of
                    MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v9
                      -> coe
                           du_writeTyped'45'keeps_4498 (coe v0) (coe v1) (coe v2) (coe v9)
                           (coe v8) (coe v3) (coe v4)
                    MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v4
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe v4
-- Once.CCC.Machine.SMCore.AbstractExec.sigop-store-id
d_sigop'45'store'45'id_5196 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'store'45'id_5196 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.go
d_go_5212 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  T_LocState_1044 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_go_5212 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.lit-value
d_lit'45'value_5218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 -> AgdaAny -> AgdaAny
d_lit'45'value_5218 v0 ~v1 v2 v3 = du_lit'45'value_5218 v0 v2 v3
du_lit'45'value_5218 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  MAlonzo.Code.Once.Type.T_FitsInReg_24 -> AgdaAny -> AgdaAny
du_lit'45'value_5218 v0 v1 v2
  = case coe v1 of
      MAlonzo.Code.Once.Type.C_fits'45'int_26
        -> coe
             MAlonzo.Code.Once.Spec.Word.d_fromℤ_22
             (coe
                mulInt (coe (8 :: Integer))
                (coe
                   MAlonzo.Code.Once.CCC.FrameSemantics.d_frame'45'word_138 (coe v0)))
             (coe v2)
      MAlonzo.Code.Once.Type.C_fits'45'float_28
        -> coe
             MAlonzo.Code.Once.Float.Word.d_round_58
             (coe
                MAlonzo.Code.Once.CCC.FrameSemantics.d_float'45'format_174
                (coe v0))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.heapRefOf
d_heapRefOf_5224 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> Maybe Integer
d_heapRefOf_5224 ~v0 v1 = du_heapRefOf_5224 v1
du_heapRefOf_5224 :: T_StoredValue_64 -> Maybe Integer
du_heapRefOf_5224 v0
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
d_freeAtMem_5228 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_freeAtMem_5228 ~v0 v1 v2 = du_freeAtMem_5228 v1 v2
du_freeAtMem_5228 ::
  Maybe Integer ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_freeAtMem_5228 v0 v1
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe du_clearBlock_1822 (coe v1) (coe v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeAtMark
d_freeAtMark_5236 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> (Integer -> Bool) -> Integer -> Bool
d_freeAtMark_5236 ~v0 v1 v2 v3 = du_freeAtMark_5236 v1 v2 v3
du_freeAtMark_5236 ::
  Maybe Integer -> (Integer -> Bool) -> Integer -> Bool
du_freeAtMark_5236 v0 v1 v2
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe
             MAlonzo.Code.Data.Bool.Base.d__'8744'__30
             (coe eqInt (coe v2) (coe v3)) (coe v1 v2)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1 v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem
d_freeMem_5248 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
d_freeMem_5248 ~v0 v1 v2 = du_freeMem_5248 v1 v2
du_freeMem_5248 ::
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  Maybe T_StoredValue_64
du_freeMem_5248 v0 v1
  = coe du_freeAtMem_5228 (coe du_heapRefOf_5224 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeMark
d_freeMark_5254 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> (Integer -> Bool) -> Integer -> Bool
d_freeMark_5254 ~v0 v1 v2 = du_freeMark_5254 v1 v2
du_freeMark_5254 ::
  T_StoredValue_64 -> (Integer -> Bool) -> Integer -> Bool
du_freeMark_5254 v0 v1
  = coe du_freeAtMark_5236 (coe du_heapRefOf_5224 (coe v0)) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-keeps
d_freeMem'45'keeps_5268 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> AgdaAny
d_freeMem'45'keeps_5268 ~v0 ~v1 v2 ~v3 v4 v5 v6
  = du_freeMem'45'keeps_5268 v2 v4 v5 v6
du_freeMem'45'keeps_5268 ::
  T_StoredValue_64 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> AgdaAny
du_freeMem'45'keeps_5268 v0 v1 v2 v3
  = coe
      du_at_5296 (coe v1) (coe v2) (coe v3)
      (coe du_heapRefOf_5224 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.clear
d_clear_5292 ::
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
d_clear_5292 ~v0 ~v1 ~v2 ~v3 ~v4 v5 v6 ~v7 ~v8 v9
  = du_clear_5292 v5 v6 v9
du_clear_5292 ::
  AgdaAny ->
  AgdaAny ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 -> AgdaAny
du_clear_5292 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Relation.Nullary.Decidable.Core.C__because__32 v3 v4
        -> if coe v3
             then coe seq (coe v4) (coe v0)
             else coe seq (coe v4) (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5296 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (Maybe T_StoredValue_64 -> ()) ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> Maybe Integer -> AgdaAny
d_at_5296 ~v0 ~v1 ~v2 ~v3 v4 v5 v6 v7 = du_at_5296 v4 v5 v6 v7
du_at_5296 ::
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  AgdaAny -> AgdaAny -> Maybe Integer -> AgdaAny
du_at_5296 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v4
        -> coe
             du_clear_5292 (coe v1) (coe v2)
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
d_freeMem'45'just_5308 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'just_5308 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.clear-no
d_clear'45'no_5330 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Relation.Nullary.Decidable.Core.T_Dec_20 ->
  Maybe T_StoredValue_64 ->
  (MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
   MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_clear'45'no_5330 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.≡ᵇ-false
d_'8801''7495''45'false_5340 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_'8801''7495''45'false_5340 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.∨-false
d_'8744''45'false_5352 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'false_5352 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-miss
d_freeMem'45'miss_5362 ::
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
d_freeMem'45'miss_5362 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMem-unmarked
d_freeMem'45'unmarked_5382 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
   Maybe T_StoredValue_64) ->
  (Integer -> Bool) ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMem'45'unmarked_5382 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5400 ::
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
d_at_5400 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeMark-mono
d_freeMark'45'mono_5412 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_freeMark'45'mono_5412 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.∨-true
d_'8744''45'true_5430 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Bool ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_'8744''45'true_5430 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.at
d_at_5436 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  (Integer -> Bool) ->
  Integer ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  Maybe Integer -> MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_at_5436 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.freeBlock
d_freeBlock_5440 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_freeBlock_5440 ~v0 v1 v2 v3 = du_freeBlock_5440 v1 v2 v3
du_freeBlock_5440 ::
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_freeBlock_5440 v0 v1 v2
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         C_mkLocState_1080 (coe d_regs_1064 (coe v1))
         (coe d_stackMem_1066 (coe v1))
         (coe du_freeMem_5248 (coe v0) (coe d_heapMem_1068 (coe v1)))
         (coe d_halted_1070 (coe v1)) (coe d_ev'45'log_1072 (coe v1))
         (coe d_left_1074 (coe v1)) (coe d_faulted_1076 (coe v1))
         (coe d_rdead_1078 (coe v1)))
      (coe
         C_mkAllocState_1574 (coe d_current'45'frame_1560 (coe v2))
         (coe d_saved'45'frames_1562 (coe v2))
         (coe d_frame'45'slots_1564 (coe v2))
         (coe d_next'45'slot_1566 (coe v2))
         (coe d_next'45'heap'45'ref_1568 (coe v2))
         (coe d_block'45'size_1570 (coe v2))
         (coe du_freeMark_5254 (coe v0) (coe d_freed_1572 (coe v2))))
-- Once.CCC.Machine.SMCore.AbstractExec.baseAt
d_baseAt_5448 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_StoredValue_64 ->
  (Integer -> Integer) -> (Integer -> Bool) -> Bool
d_baseAt_5448 ~v0 v1 v2 v3 v4 = du_baseAt_5448 v1 v2 v3 v4
du_baseAt_5448 ::
  Integer ->
  T_StoredValue_64 ->
  (Integer -> Integer) -> (Integer -> Bool) -> Bool
du_baseAt_5448 v0 v1 v2 v3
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
d_baseOk_5464 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer -> T_StoredValue_64 -> T_AllocState_1430 -> Bool
d_baseOk_5464 ~v0 v1 v2 v3 = du_baseOk_5464 v1 v2 v3
du_baseOk_5464 ::
  Integer -> T_StoredValue_64 -> T_AllocState_1430 -> Bool
du_baseOk_5464 v0 v1 v2
  = coe
      du_baseAt_5448 (coe v0) (coe v1)
      (coe d_block'45'size_1570 (coe v2)) (coe d_freed_1572 (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.baseOk-alloc
d_baseOk'45'alloc_5480 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  T_StoredValue_64 ->
  T_AllocState_1430 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_baseOk'45'alloc_5480 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.sameBlock
d_sameBlock_5496 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Maybe Integer -> Maybe Integer -> Bool
d_sameBlock_5496 ~v0 v1 v2 = du_sameBlock_5496 v1 v2
du_sameBlock_5496 :: Maybe Integer -> Maybe Integer -> Bool
du_sameBlock_5496 v0 v1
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
d_linkOf_5504 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 -> T_LocState_1044 -> Maybe T_StoredValue_64
d_linkOf_5504 ~v0 v1 v2 = du_linkOf_5504 v1 v2
du_linkOf_5504 ::
  T_StoredValue_64 -> T_LocState_1044 -> Maybe T_StoredValue_64
du_linkOf_5504 v0 v1
  = coe
      du_linkAt_5514 (coe v1) (coe du_sv'45'as'45'loc_2398 (coe v0))
-- Once.CCC.Machine.SMCore.AbstractExec._.linkAt
d_linkAt_5514 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
d_linkAt_5514 ~v0 ~v1 v2 v3 = du_linkAt_5514 v2 v3
du_linkAt_5514 ::
  T_LocState_1044 ->
  Maybe MAlonzo.Code.Once.CCC.Machine.Locations.T_ValueLocation_12 ->
  Maybe T_StoredValue_64
du_linkAt_5514 v0 v1
  = case coe v1 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v2
        -> coe
             du_readLoc_1650 (coe v0)
             (coe du_offsetLoc_90 (coe v2) (coe d_free'45'link_3724))
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.chainFault
d_chainFault_5518 ::
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainFault_5518 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
      (coe
         C_mkLocState_1080 (coe d_regs_1064 (coe v0))
         (coe d_stackMem_1066 (coe v0)) (coe d_heapMem_1068 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe d_ev'45'log_1072 (coe v0)) (coe d_left_1074 (coe v0))
         (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
         (coe d_rdead_1078 (coe v0)))
      (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.chainFree
d_chainFree_5524 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainFree_5524 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_1080 (coe d_regs_1064 (coe v5))
                (coe d_stackMem_1066 (coe v5)) (coe d_heapMem_1068 (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_ev'45'log_1072 (coe v5)) (coe d_left_1074 (coe v5))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_rdead_1078 (coe v5)))
             (coe v6)
      _ -> let v7 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_chainStep_5526 (coe v0) (coe v1) (coe v7) (coe v3) (coe v4)
                (coe du_baseOk_5464 (coe v1) (coe v3) (coe v6))
                (coe
                   du_sameBlock_5496 (coe du_heapRefOf_5224 (coe v3))
                   (coe du_heapRefOf_5224 (coe v4)))
                (coe du_linkOf_5504 (coe v3) (coe v5)) (coe v5) (coe v6))
-- Once.CCC.Machine.SMCore.AbstractExec.chainStep
d_chainStep_5526 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainStep_5526 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = if coe v5
      then if coe v6
             then coe du_freeBlock_5440 (coe v3) (coe v8) (coe v9)
             else (case coe v7 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                       -> coe
                            d_chainOn_5528 (coe v0) (coe v1) (coe v2) (coe v10) (coe v4)
                            (coe du_freeBlock_5440 (coe v3) (coe v8) (coe v9))
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe
                               C_mkLocState_1080 (coe d_regs_1064 (coe v8))
                               (coe d_stackMem_1066 (coe v8)) (coe d_heapMem_1068 (coe v8))
                               (coe v5) (coe d_ev'45'log_1072 (coe v8)) (coe d_left_1074 (coe v8))
                               (coe v5) (coe d_rdead_1078 (coe v8)))
                            (coe v9)
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_1080 (coe d_regs_1064 (coe v8))
                (coe d_stackMem_1066 (coe v8)) (coe d_heapMem_1068 (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_ev'45'log_1072 (coe v8)) (coe d_left_1074 (coe v8))
                (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                (coe d_rdead_1078 (coe v8)))
             (coe v9)
-- Once.CCC.Machine.SMCore.AbstractExec.chainOn
d_chainOn_5528 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14 ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chainOn_5528 v0 v1 v2 v3 v4 v5
  = case coe v5 of
      MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v6 v7
        -> coe
             d_chainFree_5524 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
             (coe v6) (coe v7)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.chain-alloc
d_chain'45'alloc_5634 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_chain'45'alloc_5634 v0 v1 v2 v3 v4 v5 v6
  = case coe v2 of
      0 -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_freed_1572 (coe v6)) erased
      _ -> let v7 = subInt (coe v2) (coe (1 :: Integer)) in
           coe
             (coe
                d_step'45'alloc_5656 (coe v0) (coe v1) (coe v7) (coe v3) (coe v4)
                (coe du_baseOk_5464 (coe v1) (coe v3) (coe v6))
                (coe
                   du_sameBlock_5496 (coe du_heapRefOf_5224 (coe v3))
                   (coe du_heapRefOf_5224 (coe v4)))
                (coe du_linkOf_5504 (coe v3) (coe v5)) (coe v5) (coe v6))
-- Once.CCC.Machine.SMCore.AbstractExec.step-alloc
d_step'45'alloc_5656 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_step'45'alloc_5656 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = if coe v5
      then if coe v6
             then coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe du_freeMark_5254 (coe v3) (coe d_freed_1572 (coe v9))) erased
             else (case coe v7 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v10
                       -> coe
                            d_chain'45'alloc_5634 (coe v0) (coe v1) (coe v2) (coe v10) (coe v4)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe du_freeBlock_5440 (coe v3) (coe v8) (coe v9)))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_freeBlock_5440 (coe v3) (coe v8) (coe v9)))
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
                       -> coe
                            MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                            (coe d_freed_1572 (coe v9)) erased
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_freed_1572 (coe v9)) erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-ind
d_chain'45'ind_5760 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 -> T_AllocState_1430 -> ()) ->
  (T_StoredValue_64 ->
   T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny) ->
  (T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny
d_chain'45'ind_5760 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10
  = du_chain'45'ind_5760 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10
du_chain'45'ind_5760 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_StoredValue_64 ->
   T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny) ->
  (T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny
du_chain'45'ind_5760 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9
  = case coe v4 of
      0 -> coe v2 v7 v8 v9
      _ -> let v10 = subInt (coe v4) (coe (1 :: Integer)) in
           coe
             (coe
                du_step'45'ind_5792 (coe v0) (coe v1) (coe v2) (coe v3) (coe v10)
                (coe v5) (coe v6) (coe du_baseOk_5464 (coe v3) (coe v5) (coe v8))
                (coe
                   du_sameBlock_5496 (coe du_heapRefOf_5224 (coe v5))
                   (coe du_heapRefOf_5224 (coe v6)))
                (coe du_linkOf_5504 (coe v5) (coe v7)) (coe v7) (coe v8) (coe v9))
-- Once.CCC.Machine.SMCore.AbstractExec.step-ind
d_step'45'ind_5792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 -> T_AllocState_1430 -> ()) ->
  (T_StoredValue_64 ->
   T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny) ->
  (T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny
d_step'45'ind_5792 v0 ~v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
  = du_step'45'ind_5792 v0 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13
du_step'45'ind_5792 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_StoredValue_64 ->
   T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny) ->
  (T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 -> T_AllocState_1430 -> AgdaAny -> AgdaAny
du_step'45'ind_5792 v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
  = if coe v7
      then if coe v8
             then coe v1 v5 v10 v11 v12
             else (case coe v9 of
                     MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v13
                       -> coe
                            du_chain'45'ind_5760 (coe v0) (coe v1) (coe v2) (coe v3) (coe v4)
                            (coe v13) (coe v6)
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                               (coe du_freeBlock_5440 (coe v5) (coe v10) (coe v11)))
                            (coe
                               MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                               (coe du_freeBlock_5440 (coe v5) (coe v10) (coe v11)))
                            (coe v1 v5 v10 v11 v12)
                     MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18 -> coe v2 v10 v11 v12
                     _ -> MAlonzo.RTE.mazUnreachableError)
      else coe v2 v10 v11 v12
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks
d_KeepsMarks_5922 a0 a1 = ()
data T_KeepsMarks_5922 = C_constructor_5954
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-upd
d_km'45'upd_5944 ::
  T_KeepsMarks_5922 ->
  T_AllocState_1430 ->
  (Integer -> Bool) ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'upd_5944 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-fr
d_km'45'fr_5948 ::
  T_KeepsMarks_5922 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'fr_5948 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.KeepsMarks.km-size
d_km'45'size_5952 ::
  T_KeepsMarks_5922 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'size_5952 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.km-free
d_km'45'free_5964 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_AllocState_1430 -> T_AllocState_1430) ->
  T_KeepsMarks_5922 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_km'45'free_5964 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-state
d_chain'45'state_5992 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  (T_AllocState_1430 -> T_AllocState_1430) ->
  T_KeepsMarks_5922 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'state_5992 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-state
d_step'45'state_6014 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  (T_AllocState_1430 -> T_AllocState_1430) ->
  T_KeepsMarks_5922 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'state_6014 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-keeps
d_chain'45'keeps_6136 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (T_LocState_1044 -> AgdaAny) ->
  (T_LocState_1044 ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe T_StoredValue_64) ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (T_LocState_1044 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'keeps_6136 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-keeps
d_step'45'keeps_6166 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  () ->
  (T_LocState_1044 -> AgdaAny) ->
  (T_LocState_1044 ->
   (MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
    Maybe T_StoredValue_64) ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  (T_LocState_1044 ->
   MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12) ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'keeps_6166 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-flt
d_chain'45'flt_6294 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'flt_6294 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-flt
d_step'45'flt_6314 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'flt_6314 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-heap
d_chain'45'heap_6416 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Once.Memory.HeapAddress.T_HeapLocation_38 ->
  T_StoredValue_64 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'heap_6416 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-halt
d_chain'45'halt_6468 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'halt_6468 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._.out
d_out_6488 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_out_6488 = erased
-- Once.CCC.Machine.SMCore.AbstractExec._._.t≢f
d_t'8802'f_6498 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Data.Irrelevant.T_Irrelevant_20
d_t'8802'f_6498 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.chain-alloc-upd
d_chain'45'alloc'45'upd_6532 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  (T_AllocState_1430 -> T_AllocState_1430) ->
  T_KeepsMarks_5922 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_chain'45'alloc'45'upd_6532 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.step-alloc-upd
d_step'45'alloc'45'upd_6554 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Integer ->
  Integer ->
  T_StoredValue_64 ->
  T_StoredValue_64 ->
  Bool ->
  Bool ->
  Maybe T_StoredValue_64 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  (T_AllocState_1430 -> T_AllocState_1430) ->
  T_KeepsMarks_5922 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_step'45'alloc'45'upd_6554 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.reg-in
d_reg'45'in_6654 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> Bool
d_reg'45'in_6654 v0 v1 = coe d_regIn_1210 (coe v0) (coe v1)
-- Once.CCC.Machine.SMCore.AbstractExec.reg-rd
d_reg'45'rd_6658 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 -> T_AbstractReg_54 -> Bool
d_reg'45'rd_6658 v0 v1 v2
  = coe d_regRd_1222 (coe v0) (coe v1) (coe v2)
-- Once.CCC.Machine.SMCore.AbstractExec.place-rd
d_place'45'rd_6664 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Place_3666 -> T_LocState_1044 -> Bool
d_place'45'rd_6664 v0 v1 v2
  = case coe v1 of
      C_p'45'slot_3668 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_p'45'at_3670 v3 v4
        -> coe d_reg'45'rd_6658 (coe v0) (coe v2) (coe v3)
      C_p'45'rec_3672 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.src-rd
d_src'45'rd_6674 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3674 -> T_LocState_1044 -> Bool
d_src'45'rd_6674 v0 v1 v2
  = case coe v1 of
      C_s'45'reg_3676 v3
        -> coe d_reg'45'rd_6658 (coe v0) (coe v2) (coe v3)
      C_s'45'word_3678 v3
        -> coe d_place'45'rd_6664 (coe v0) (coe v3) (coe v2)
      C_s'45'addr'45'slot_3680 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'addr'45'at_3682 v3 v4
        -> coe d_reg'45'rd_6658 (coe v0) (coe v2) (coe v3)
      C_s'45'tag_3684 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'const_3690 v3 v4 v5
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      C_s'45'code_3692 v3 -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.mv-rd
d_mv'45'rd_6696 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 -> T_AbstractReg_54 -> T_AbstractReg_54 -> Bool
d_mv'45'rd_6696 v0 v1 v2 v3
  = let v4 = d_reg'45'rd_6658 (coe v0) (coe v1) (coe v2) in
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
d_src'45'rd'45'to_6708 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3674 -> T_AbstractReg_54 -> T_LocState_1044 -> Bool
d_src'45'rd'45'to_6708 v0 v1 v2 v3
  = let v4 = d_src'45'rd_6674 (coe v0) (coe v1) (coe v3) in
    coe
      (case coe v1 of
         C_s'45'reg_3676 v5
           -> coe d_mv'45'rd_6696 (coe v0) (coe v3) (coe v5) (coe v2)
         _ -> coe v4)
-- Once.CCC.Machine.SMCore.AbstractExec.load-ok?
d_load'45'ok'63'_6722 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3674 -> T_AbstractReg_54 -> T_LocState_1044 -> Bool
d_load'45'ok'63'_6722 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_src'45'rd'45'to_6708 (coe v0) (coe v1) (coe v2) (coe v3))
      (coe d_reg'45'in_6654 (coe v0) (coe v2))
-- Once.CCC.Machine.SMCore.AbstractExec.st-rd
d_st'45'rd_6730 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_LocState_1044 -> T_AbstractReg_54 -> T_Place_3666 -> Bool
d_st'45'rd_6730 v0 v1 v2 v3
  = case coe v3 of
      C_p'45'slot_3668 v4
        -> coe d_reg'45'rd_6658 (coe v0) (coe v1) (coe v2)
      C_p'45'at_3670 v4 v5
        -> coe d_reg'45'rd_6658 (coe v0) (coe v1) (coe v2)
      C_p'45'rec_3672 v4 -> coe d_reg'45'in_6654 (coe v0) (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.store-ok?
d_store'45'ok'63'_6744 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 -> T_Place_3666 -> T_LocState_1044 -> Bool
d_store'45'ok'63'_6744 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.Bool.Base.d__'8743'__24
      (coe d_st'45'rd_6730 (coe v0) (coe v3) (coe v1) (coe v2))
      (coe d_place'45'rd_6664 (coe v0) (coe v2) (coe v3))
-- Once.CCC.Machine.SMCore.AbstractExec.reg-guard
d_reg'45'guard_6752 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool -> T_LocState_1044 -> T_LocState_1044 -> T_LocState_1044
d_reg'45'guard_6752 ~v0 v1 = du_reg'45'guard_6752 v1
du_reg'45'guard_6752 ::
  Bool -> T_LocState_1044 -> T_LocState_1044 -> T_LocState_1044
du_reg'45'guard_6752 v0
  = if coe v0
      then coe (\ v1 v2 -> v2)
      else coe
             (\ v1 v2 ->
                coe
                  C_mkLocState_1080 (coe d_regs_1064 (coe v1))
                  (coe d_stackMem_1066 (coe v1)) (coe d_heapMem_1068 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_ev'45'log_1072 (coe v1)) (coe d_left_1074 (coe v1))
                  (coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10)
                  (coe d_rdead_1078 (coe v1)))
-- Once.CCC.Machine.SMCore.AbstractExec.load-src
d_load'45'src_6762 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3674 ->
  T_AbstractReg_54 ->
  T_LocState_1044 -> T_AllocState_1430 -> T_LocState_1044
d_load'45'src_6762 v0 v1
  = case coe v1 of
      C_s'45'reg_3676 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_1080
                  (coe du_mv'45'reg_370 (coe d_regs_1064 (coe v4)) (coe v2) (coe v3))
                  (coe d_stackMem_1066 (coe v4)) (coe d_heapMem_1068 (coe v4))
                  (coe d_halted_1070 (coe v4)) (coe d_ev'45'log_1072 (coe v4))
                  (coe d_left_1074 (coe v4)) (coe d_faulted_1076 (coe v4))
                  (coe d_rdead_1078 (coe v4)))
      C_s'45'word_3678 v2
        -> case coe v2 of
             C_p'45'slot_3668 v3
               -> coe
                    (\ v4 v5 v6 ->
                       coe
                         du_exec'45'load'45'with'45'value_2510 v4
                         (coe
                            du_readLoc_1650 (coe v5)
                            (coe
                               MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                               (coe d_current'45'frame_1560 (coe v6)) (coe v3)))
                         v5)
             C_p'45'at_3670 v3 v4
               -> coe
                    (\ v5 v6 v7 ->
                       coe
                         du_exec'45'load'45'at'45'resolved_2606 v4 v5
                         (d_frame'45'gate_2730
                            (coe v0) (coe v7) (coe v4)
                            (coe
                               du_sv'45'as'45'loc_2398
                               (coe du_readReg_172 (coe d_regs_1064 (coe v6)) (coe v3))))
                         v6)
             C_p'45'rec_3672 v3
               -> coe
                    (\ v4 v5 v6 ->
                       coe
                         du_rec'45'load_2552 v4 v3
                         (coe du_rec'45'gate_2724 (coe v6) (coe v3)) v5)
             _ -> MAlonzo.RTE.mazUnreachableError
      C_s'45'addr'45'slot_3680 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_1080
                  (coe
                     du_writeReg_184 (d_regs_1064 (coe v4)) v3
                     (coe
                        C_SV'45'Ptr_68
                        (coe
                           MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                           (coe d_current'45'frame_1560 (coe v5)) (coe v2))))
                  (coe d_stackMem_1066 (coe v4)) (coe d_heapMem_1068 (coe v4))
                  (coe d_halted_1070 (coe v4)) (coe d_ev'45'log_1072 (coe v4))
                  (coe d_left_1074 (coe v4)) (coe d_faulted_1076 (coe v4))
                  (coe d_rdead_1078 (coe v4)))
      C_s'45'addr'45'at_3682 v2 v3
        -> coe
             (\ v4 v5 v6 ->
                coe
                  du_exec'45'addr'45'at'45'resolved_2670 v4
                  (d_block'45'size_1570 (coe v6)) v3
                  (coe
                     du_heap'45'gate_2750
                     (coe
                        du_sv'45'as'45'loc_2398
                        (coe du_readReg_172 (coe d_regs_1064 (coe v5)) (coe v2))))
                  v5)
      C_s'45'tag_3684 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_1080
                  (coe
                     du_writeReg_184 (d_regs_1064 (coe v4)) v3
                     (coe C_SV'45'Tag_70 (coe v2)))
                  (coe d_stackMem_1066 (coe v4)) (coe d_heapMem_1068 (coe v4))
                  (coe d_halted_1070 (coe v4)) (coe d_ev'45'log_1072 (coe v4))
                  (coe d_left_1074 (coe v4)) (coe d_faulted_1076 (coe v4))
                  (coe d_rdead_1078 (coe v4)))
      C_s'45'const_3690 v2 v3 v4
        -> coe
             (\ v5 v6 v7 ->
                coe
                  C_mkLocState_1080
                  (coe
                     du_writeReg_184 (d_regs_1064 (coe v6)) v5
                     (coe
                        C_SV'45'Lit_74 (coe v2) (coe v3)
                        (coe du_lit'45'value_5218 (coe v0) (coe v3) (coe v4))))
                  (coe d_stackMem_1066 (coe v6)) (coe d_heapMem_1068 (coe v6))
                  (coe d_halted_1070 (coe v6)) (coe d_ev'45'log_1072 (coe v6))
                  (coe d_left_1074 (coe v6)) (coe d_faulted_1076 (coe v6))
                  (coe d_rdead_1078 (coe v6)))
      C_s'45'code_3692 v2
        -> coe
             (\ v3 v4 v5 ->
                coe
                  C_mkLocState_1080
                  (coe
                     du_writeReg_184 (d_regs_1064 (coe v4)) v3
                     (coe C_SV'45'Code_76 (coe v2)))
                  (coe d_stackMem_1066 (coe v4)) (coe d_heapMem_1068 (coe v4))
                  (coe d_halted_1070 (coe v4)) (coe d_ev'45'log_1072 (coe v4))
                  (coe d_left_1074 (coe v4)) (coe d_faulted_1076 (coe v4))
                  (coe d_rdead_1078 (coe v4)))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.store-place
d_store'45'place_6842 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_Place_3666 ->
  T_LocState_1044 -> T_AllocState_1430 -> T_LocState_1044
d_store'45'place_6842 v0 v1 v2 v3 v4
  = case coe v2 of
      C_p'45'slot_3668 v5
        -> coe
             d_writeLoc_1848 (coe v0) (coe v3)
             (coe
                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtStack_16
                (coe d_current'45'frame_1560 (coe v4)) (coe v5))
             (coe du_readReg_172 (coe d_regs_1064 (coe v3)) (coe v1))
      C_p'45'at_3670 v5 v6
        -> coe
             d_exec'45'store'45'at'45'resolved_2640 v0
             (\ v7 ->
                coe
                  MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                  (coe d_freed_1572 v4 v7) (coe (0 :: Integer))
                  (coe d_block'45'size_1570 v4 v7))
             v6
             (d_frame'45'gate_2730
                (coe v0) (coe v4) (coe v6)
                (coe
                   du_sv'45'as'45'loc_2398
                   (coe du_readReg_172 (coe d_regs_1064 (coe v3)) (coe v5))))
             (coe du_readReg_172 (coe d_regs_1064 (coe v3)) (coe v1)) v3
      C_p'45'rec_3672 v5
        -> coe
             d_rec'45'store_2594 (coe v0) (coe v5)
             (coe du_rec'45'gate_2724 (coe v4) (coe v5))
             (coe du_reg'45'ok_202 (coe d_regs_1064 (coe v3)) (coe v1))
             (coe du_readReg_172 (coe d_regs_1064 (coe v3)) (coe v1)) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-abstract
d_exec'45'abstract_6870 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3694 ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'abstract_6870 v0 v1 v2 v3
  = case coe v1 of
      C_instr'45'load_3696 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_reg'45'guard_6752
                (d_load'45'ok'63'_6722 (coe v0) (coe v4) (coe v5) (coe v2)) v2
                (coe d_load'45'src_6762 v0 v4 v5 v2 v3))
             (coe v3)
      C_instr'45'store_3698 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                du_reg'45'guard_6752
                (d_store'45'ok'63'_6744 (coe v0) (coe v4) (coe v5) (coe v2)) v2
                (d_store'45'place_6842
                   (coe v0) (coe v4) (coe v5) (coe v2) (coe v3)))
             (coe v3)
      C_instr'45'call'45'closure_3700
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'sigop_3706 v4 v5 v6
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_1080
                (coe
                   du_sigop'45'regs_286 (coe v0) (coe v5) (coe v6)
                   (coe d_out'45'ok_154 (coe d_regs_1064 (coe v2)))
                   (coe
                      du_writeReg_184 (d_regs_1064 (coe v2)) (coe C_Output_58)
                      (d_exec'45'sigop'45'output_4906
                         (coe v0) (coe v4) (coe v5) (coe v6) (coe v2))))
                (coe
                   d_stackMem_1066
                   (coe
                      d_sigop'45'store_5132 (coe v0) (coe v4) (coe v5) (coe v6)
                      (coe v2)))
                (coe
                   d_heapMem_1068
                   (coe
                      d_sigop'45'store_5132 (coe v0) (coe v4) (coe v5) (coe v6)
                      (coe v2)))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe du_exec'45'sigop'45'halts_4972 (coe v4) (coe v6) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d_not_22
                      (coe
                         d_sigop'45'gate_5116 (coe v0) (coe v4) (coe v5) (coe v3) (coe v6)
                         (coe v2))))
                (coe
                   MAlonzo.Code.Data.List.Base.du__'43''43'__32
                   (coe d_ev'45'log_1072 (coe v2))
                   (coe du_sigop'45'events_4896 (coe v4) (coe v6) (coe v2)))
                (coe d_left_1074 (coe v2))
                (coe
                   MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                   (coe du_exec'45'sigop'45'faults_4942 (coe v4) (coe v6) (coe v2))
                   (coe
                      MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                      (coe
                         MAlonzo.Code.Data.Bool.Base.d_not_22
                         (coe
                            d_sigop'45'gate_5116 (coe v0) (coe v4) (coe v5) (coe v3) (coe v6)
                            (coe v2)))
                      (coe d_faulted_1076 (coe v2))))
                (coe d_rdead_1078 (coe v2)))
             (coe v3)
      C_instr'45'save'45'closure'45'reg_3708
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'alloc'45'heap_3710 v4 v5
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                C_mkLocState_1080
                (coe
                   du_writeReg_184
                   (coe du_dropScratch_452 (coe v4) (coe d_regs_1064 (coe v2))) v4
                   (coe
                      C_SV'45'Ptr_68
                      (coe
                         MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                         (coe
                            MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                            (coe
                               MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                               (coe d_next'45'heap'45'ref_1568 (coe v3)))))))
                (coe d_stackMem_1066 (coe v2)) (coe d_heapMem_1068 (coe v2))
                (coe d_halted_1070 (coe v2)) (coe d_ev'45'log_1072 (coe v2))
                (coe d_left_1074 (coe v2)) (coe d_faulted_1076 (coe v2))
                (coe d_rdead_1078 (coe v2)))
             (coe
                C_mkAllocState_1574 (coe d_current'45'frame_1560 (coe v3))
                (coe d_saved'45'frames_1562 (coe v3))
                (coe d_frame'45'slots_1564 (coe v3))
                (coe d_next'45'slot_1566 (coe v3))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                   (coe
                      MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                      (coe
                         MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                         (coe d_next'45'heap'45'ref_1568 (coe v3)))))
                (coe
                   d_size'45'with_1418 (coe v5)
                   (coe d_next'45'heap'45'ref_1568 (coe v3))
                   (coe d_block'45'size_1570 (coe v3)))
                (coe d_freed_1572 (coe v3)))
      C_instr'45'reg'45'op_3712 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe d_exec'45'reg'45'op_1384 (coe v0) (coe v4) (coe v2)) (coe v3)
      C_instr'45'ctrl_3714 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'free'45'heap_3716 v4
        -> coe
             du_freeBlock_5440
             (coe du_readReg_172 (coe d_regs_1064 (coe v2)) (coe C_Input1_56))
             (coe v2) (coe v3)
      C_instr'45'room_3718 v4
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      C_instr'45'free'45'chain_3720 v4
        -> coe
             d_chainFree_5524 (coe v0) (coe v4)
             (coe d_next'45'heap'45'ref_1568 (coe v3))
             (coe du_readReg_172 (coe d_regs_1064 (coe v2)) (coe C_Output_58))
             (coe du_readReg_172 (coe d_regs_1064 (coe v2)) (coe C_Input1_56))
             (coe v2) (coe v3)
      C_instr'45'list_3722 v4
        -> case coe v4 of
             C_l'45'take_862 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_mkLocState_1080
                       (coe
                          du_writeReg_184 (d_regs_1064 (coe v2)) v5
                          (coe C_SV'45'Tag_70 (coe (0 :: Integer))))
                       (coe d_stackMem_1066 (coe v2)) (coe d_heapMem_1068 (coe v2))
                       (coe d_halted_1070 (coe v2)) (coe d_ev'45'log_1072 (coe v2))
                       (coe d_left_1074 (coe v2)) (coe d_faulted_1076 (coe v2))
                       (coe d_rdead_1078 (coe v2)))
                    (coe v3)
             C_l'45'give_864 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
             C_l'45'bump_866 v5 v6
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                    (coe
                       C_mkLocState_1080
                       (coe
                          du_writeReg_184
                          (coe du_dropScratch_452 (coe v5) (coe d_regs_1064 (coe v2))) v5
                          (coe
                             C_SV'45'Ptr_68
                             (coe
                                MAlonzo.Code.Once.CCC.Machine.Locations.C_AtDynamic_18
                                (coe
                                   MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                                   (coe
                                      MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                                      (coe d_next'45'heap'45'ref_1568 (coe v3)))))))
                       (coe d_stackMem_1066 (coe v2)) (coe d_heapMem_1068 (coe v2))
                       (coe d_halted_1070 (coe v2)) (coe d_ev'45'log_1072 (coe v2))
                       (coe d_left_1074 (coe v2)) (coe d_faulted_1076 (coe v2))
                       (coe d_rdead_1078 (coe v2)))
                    (coe
                       C_mkAllocState_1574 (coe d_current'45'frame_1560 (coe v3))
                       (coe d_saved'45'frames_1562 (coe v3))
                       (coe d_frame'45'slots_1564 (coe v3))
                       (coe d_next'45'slot_1566 (coe v3))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe
                             MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                             (coe
                                MAlonzo.Code.Once.Allocator.AbstractInstance.du_alloc'45'impl_52
                                (coe d_next'45'heap'45'ref_1568 (coe v3)))))
                       (coe
                          d_size'45'with_1418 (coe v6)
                          (coe d_next'45'heap'45'ref_1568 (coe v3))
                          (coe d_block'45'size_1570 (coe v3)))
                       (coe d_freed_1572 (coe v3)))
             C_l'45'bumpt_868 v5 v6
               -> coe
                    d_exec'45'abstract_6870 (coe v0)
                    (coe C_instr'45'list_3722 (coe C_l'45'bump_866 (coe v5) (coe v6)))
                    (coe v2) (coe v3)
             C_l'45'fits_870
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
             C_l'45'room_872 v5
               -> coe
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace
d_exec'45'trace_6872 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  [T_AbstractInstr_3694] ->
  T_LocState_1044 ->
  T_AllocState_1430 -> MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_exec'45'trace_6872 v0 v1 v2 v3
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
      (:) v4 v5
        -> let v6 = d_halted_1070 (coe v2) in
           coe
             (if coe v6
                then coe
                       MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v2) (coe v3)
                else coe
                       d_exec'45'trace_6872 (coe v0) (coe v5)
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                          (coe d_exec'45'abstract_6870 (coe v0) (coe v4) (coe v2) (coe v3)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                          (coe d_exec'45'abstract_6870 (coe v0) (coe v4) (coe v2) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Machine.SMCore.AbstractExec.load-pass
d_load'45'pass_7032 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_Src_3674 ->
  T_AbstractReg_54 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_load'45'pass_7032 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.store-pass
d_store'45'pass_7054 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractReg_54 ->
  T_Place_3666 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_store'45'pass_7054 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-true
d_guard'45'true_7074 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_LocState_1044 ->
  T_LocState_1044 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'true_7074 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-fault
d_guard'45'fault_7090 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  Bool ->
  T_LocState_1044 ->
  T_LocState_1044 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_guard'45'fault_7090 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.guard-keeps
d_guard'45'keeps_7110 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  (T_LocState_1044 -> ()) ->
  Bool ->
  T_LocState_1044 -> T_LocState_1044 -> AgdaAny -> AgdaAny -> AgdaAny
d_guard'45'keeps_7110 ~v0 ~v1 v2 ~v3 ~v4 v5 v6
  = du_guard'45'keeps_7110 v2 v5 v6
du_guard'45'keeps_7110 :: Bool -> AgdaAny -> AgdaAny -> AgdaAny
du_guard'45'keeps_7110 v0 v1 v2 = if coe v0 then coe v2 else coe v1
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace-cons
d_exec'45'trace'45'cons_7144 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3694 ->
  [T_AbstractInstr_3694] ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'cons_7144 = erased
-- Once.CCC.Machine.SMCore.AbstractExec.exec-trace-single
d_exec'45'trace'45'single_7190 ::
  MAlonzo.Code.Once.CCC.FrameSemantics.T_FrameSemantics_6 ->
  T_AbstractInstr_3694 ->
  T_LocState_1044 ->
  T_AllocState_1430 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_exec'45'trace'45'single_7190 = erased
