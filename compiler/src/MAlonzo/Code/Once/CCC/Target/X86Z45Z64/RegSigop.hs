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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Bool
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Maybe
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.Arith.Machine.Chain
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.RegSigop.eqR
d_eqR_10 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_eqR_10 v0 v1
  = coe
      MAlonzo.Code.Data.String.Properties.d__'61''61'__86
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
-- Once.CCC.Target.X86-64.RegSigop.nth
d_nth_16 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  Integer -> MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
d_nth_16 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r8_26
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe d_nth_16 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.opnd
d_opnd_30 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_22
d_opnd_30 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v2
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24
             (coe d_nth_16 (coe v0) (coe v2))
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v2
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_28 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.readsL
d_readsL_40 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 -> Bool
d_readsL_40 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v3
        -> coe d_eqR_10 (coe d_nth_16 (coe v0) (coe v3)) (coe v1)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.readsR
d_readsR_54 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_54 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v3 v4
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe d_readsL_40 (coe v0) (coe v1) (coe v6))
                    (coe d_readsR_54 (coe v0) (coe v1) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.swap
d_swap_68 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20
d_swap_68 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v3 v4
        -> case coe v4 of
             (:) v5 v6
               -> case coe v5 of
                    MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v7 v8
                      -> case coe v7 of
                           MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                             -> case coe v6 of
                                  []
                                    -> coe
                                         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                                         (coe
                                            MAlonzo.Code.Data.Bool.Base.d__'8743'__24
                                            (coe d_readsL_40 (coe v0) (coe v1) (coe v8))
                                            (coe
                                               MAlonzo.Code.Data.Bool.Base.d_not_22
                                               (coe d_readsL_40 (coe v0) (coe v1) (coe v3))))
                                         (coe
                                            MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30
                                            (coe v8)
                                            (coe
                                               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                               (coe
                                                  MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
                                                  (coe v7) (coe v3))
                                               (coe v6)))
                                         (coe v2)
                                  _ -> coe v2
                           _ -> coe v2
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> coe v2
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.movIn
d_movIn_84 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_22 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_movIn_84 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
              (coe
                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_32
                 (coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v0))
                 (coe v1))
              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 v3
           -> coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_eqR_10 (coe v3) (coe v0))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_32
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v0))
                      (coe v1))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
         _ -> coe v2)
-- Once.CCC.Target.X86-64.RegSigop.opsCode
d_opsCode_94 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_opsCode_94 v0 v1 v2
  = case coe v2 of
      [] -> coe v2
      (:) v3 v4
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> case coe v5 of
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_cadd_10
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_36
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v1))
                              (coe d_opnd_30 (coe v0) (coe v6)))
                           (coe d_opsCode_94 (coe v0) (coe v1) (coe v4))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_38
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v1))
                              (coe d_opnd_30 (coe v0) (coe v6)))
                           (coe d_opsCode_94 (coe v0) (coe v1) (coe v4))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.chainInto
d_chainInto_116 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_chainInto_116 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_movIn_84 (coe v2) (coe d_opnd_30 (coe v0) (coe v4)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_opsCode_94 (coe v0) (coe v2) (coe v5))
                (coe
                   d_movIn_84 (coe v1)
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.chainCode
d_chainCode_128 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_chainCode_128 v0 v1 v2
  = coe
      du_chainSwapped_140 (coe v0) (coe v1)
      (coe d_swap_68 (coe v0) (coe v1) (coe v2))
-- Once.CCC.Target.X86-64.RegSigop._.chainSwapped
d_chainSwapped_140 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_chainSwapped_140 ~v0 ~v1 ~v2 v3 v4 v5
  = du_chainSwapped_140 v3 v4 v5
du_chainSwapped_140 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
du_chainSwapped_140 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v3 v4
        -> coe
             d_chainInto_116 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_readsR_54 (coe v0) (coe v1) (coe v4))
                (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r8_26) (coe v1))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.scalar
d_scalar_152 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
d_scalar_152 ~v0 v1 = du_scalar_152 v1
du_scalar_152 :: MAlonzo.Code.Once.Spec.Type.T_Base_84 -> Bool
du_scalar_152 v0
  = let v1 = coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8 in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.Spec.Type.C_b'45'Unit_94
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_b'45'Int_98
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         MAlonzo.Code.Once.Spec.Type.C_b'45'Float_100
           -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
         _ -> coe v1)
-- Once.CCC.Target.X86-64.RegSigop.pushes
d_pushes_154 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_pushes_154 v0
  = coe
      MAlonzo.Code.Data.List.Base.du_map_22
      (coe
         (\ v1 ->
            coe
              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_push_60
              (coe
                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v1))))
      (coe MAlonzo.Code.Data.List.Base.du_reverse_444 v0)
-- Once.CCC.Target.X86-64.RegSigop.argIn
d_argIn_160 ::
  Bool ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_argIn_160 v0 v1
  = if coe v0
      then case coe v1 of
             [] -> coe v1
             (:) v2 v3
               -> coe
                    d_movIn_84
                    (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdi_20)
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v2))
             _ -> MAlonzo.RTE.mazUnreachableError
      else coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_pushes_154 (coe v1))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_32
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24
                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdi_20))
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24
                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Target.X86-64.RegSigop.argOut
d_argOut_166 ::
  Bool ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_argOut_166 v0 v1
  = if coe v0
      then coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      else coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_36
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_28
                   (coe
                      mulInt (coe (8 :: Integer))
                      (coe MAlonzo.Code.Data.List.Base.du_length_268 v1))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.CCC.Target.X86-64.RegSigop.callCode
d_callCode_172 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  Bool ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_callCode_172 v0 v1 v2 v3
  = coe
      MAlonzo.Code.Data.List.Base.du__'43''43'__32
      (coe
         MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
         (coe
            d_eqR_10 (coe v3)
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_push_60
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24
                  (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10)))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_push_60
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24
               (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdi_20)))
         (coe
            MAlonzo.Code.Data.List.Base.du__'43''43'__32
            (coe d_argIn_160 (coe v1) (coe v2))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call'45'sym_54
                  (coe v0))
               (coe
                  MAlonzo.Code.Data.List.Base.du__'43''43'__32
                  (coe d_argOut_166 (coe v1) (coe v2))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_pop_62
                        (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdi_20))
                     (coe
                        MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                        (coe
                           d_eqR_10 (coe v3)
                           (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                        (coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_32
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v3))
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24
                                 (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10)))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_pop_62
                                 (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))))
-- Once.CCC.Target.X86-64.RegSigop.codeOr
d_codeOr_182 ::
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  Bool ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_codeOr_182 v0 v1 v2 v3 v4
  = case coe v4 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v5
        -> coe d_chainCode_128 (coe v2) (coe v3) (coe v5)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe d_callCode_172 (coe v0) (coe v1) (coe v2) (coe v3)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.rsigop-x86
d_rsigop'45'x86_206 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_rsigop'45'x86_206 ~v0 ~v1 v2 v3 v4
  = du_rsigop'45'x86_206 v2 v3 v4
du_rsigop'45'x86_206 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
du_rsigop'45'x86_206 v0 v1 v2
  = coe
      d_codeOr_182
      (coe
         MAlonzo.Code.Once.Target.Symbol.d_once'45'symbol'45'path_58
         (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v0)))
      (coe
         du_scalar_152
         (coe MAlonzo.Code.Once.SigOp.Info.d_baseA_120 (coe v0)))
      (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_76
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0)))
