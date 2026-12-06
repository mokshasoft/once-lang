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
import qualified MAlonzo.Code.Data.Bool.Base
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.String.Properties
import qualified MAlonzo.Code.Once.Arith.Machine.Chain
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.RegSigop.imm32-bound
d_imm32'45'bound_10 :: Integer
d_imm32'45'bound_10 = coe (2147483648 :: Integer)
-- Once.CCC.Target.X86-64.RegSigop.eqR
d_eqR_12 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 -> Bool
d_eqR_12 v0 v1
  = coe
      MAlonzo.Code.Data.String.Properties.d__'61''61'__86
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v0))
      (coe
         MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_showReg_42 (coe v1))
-- Once.CCC.Target.X86-64.RegSigop.nth
d_nth_18 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  Integer -> MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
d_nth_18 v0 v1
  = case coe v0 of
      [] -> coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r8_26
      (:) v2 v3
        -> case coe v1 of
             0 -> coe v2
             _ -> let v4 = subInt (coe v1) (coe (1 :: Integer)) in
                  coe (coe d_nth_18 (coe v3) (coe v4))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.opnd
d_opnd_32 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_22
d_opnd_32 v0 v1
  = case coe v1 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v2
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24
             (coe d_nth_18 (coe v0) (coe v2))
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v2
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_28 (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.readsL
d_readsL_42 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Leaf_14 -> Bool
d_readsL_42 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_lword_16 v3
        -> coe d_eqR_12 (coe d_nth_18 (coe v0) (coe v3)) (coe v1)
      MAlonzo.Code.Once.Arith.Machine.Chain.C_limm_18 v3
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.readsR
d_readsR_56 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] -> Bool
d_readsR_56 v0 v1 v2
  = case coe v2 of
      [] -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      (:) v3 v4
        -> case coe v3 of
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 v5 v6
               -> coe
                    MAlonzo.Code.Data.Bool.Base.d__'8744'__30
                    (coe d_readsL_42 (coe v0) (coe v1) (coe v6))
                    (coe d_readsR_56 (coe v0) (coe v1) (coe v4))
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.swap
d_swap_70 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20
d_swap_70 v0 v1 v2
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
                                            (coe d_readsL_42 (coe v0) (coe v1) (coe v8))
                                            (coe
                                               MAlonzo.Code.Data.Bool.Base.d_not_22
                                               (coe d_readsL_42 (coe v0) (coe v1) (coe v3))))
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
d_movIn_86 ::
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_22 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_movIn_86 v0 v1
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
                (coe d_eqR_12 (coe v3) (coe v0))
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
d_opsCode_96 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_opsCode_96 v0 v1 v2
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
                              (coe d_opnd_32 (coe v0) (coe v6)))
                           (coe d_opsCode_96 (coe v0) (coe v1) (coe v4))
                    MAlonzo.Code.Once.Arith.Machine.Chain.C_csub_12
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_38
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v1))
                              (coe d_opnd_32 (coe v0) (coe v6)))
                           (coe d_opsCode_96 (coe v0) (coe v1) (coe v4))
                    _ -> MAlonzo.RTE.mazUnreachableError
             _ -> MAlonzo.RTE.mazUnreachableError
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.chainInto
d_chainInto_118 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_chainInto_118 v0 v1 v2 v3
  = case coe v3 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v4 v5
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_movIn_86 (coe v2) (coe d_opnd_32 (coe v0) (coe v4)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_opsCode_96 (coe v0) (coe v2) (coe v5))
                (coe
                   d_movIn_86 (coe v1)
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_24 (coe v2))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.chainCode
d_chainCode_130 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_chainCode_130 v0 v1 v2
  = coe
      du_chainSwapped_142 (coe v0) (coe v1)
      (coe d_swap_70 (coe v0) (coe v1) (coe v2))
-- Once.CCC.Target.X86-64.RegSigop._.chainSwapped
d_chainSwapped_142 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_chainSwapped_142 ~v0 ~v1 ~v2 v3 v4 v5
  = du_chainSwapped_142 v3 v4 v5
du_chainSwapped_142 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
du_chainSwapped_142 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Once.Arith.Machine.Chain.C_chain_30 v3 v4
        -> coe
             d_chainInto_118 (coe v0) (coe v1)
             (coe
                MAlonzo.Code.Data.Bool.Base.du_if_then_else__44
                (coe d_readsR_56 (coe v0) (coe v1) (coe v4))
                (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r8_26) (coe v1))
             (coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.isChain
d_isChain_152 ::
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 -> Bool
d_isChain_152 v0
  = case coe v0 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v1
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_true_10
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe MAlonzo.Code.Agda.Builtin.Bool.C_false_8
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.rsigop-inline?
d_rsigop'45'inline'63'_158 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
d_rsigop'45'inline'63'_158 ~v0 ~v1 v2
  = du_rsigop'45'inline'63'_158 v2
du_rsigop'45'inline'63'_158 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 -> Bool
du_rsigop'45'inline'63'_158 v0
  = coe
      d_isChain_152
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_86
         (coe d_imm32'45'bound_10)
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0)))
-- Once.CCC.Target.X86-64.RegSigop.codeOr
d_codeOr_162 ::
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  Maybe MAlonzo.Code.Once.Arith.Machine.Chain.T_Chain_20 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_codeOr_162 v0 v1 v2
  = case coe v2 of
      MAlonzo.Code.Agda.Builtin.Maybe.C_just_16 v3
        -> coe d_chainCode_130 (coe v0) (coe v1) (coe v3)
      MAlonzo.Code.Agda.Builtin.Maybe.C_nothing_18
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ud2_66)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.RegSigop.rsigop-x86
d_rsigop'45'x86_178 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
d_rsigop'45'x86_178 ~v0 ~v1 v2 v3 v4
  = du_rsigop'45'x86_178 v2 v3 v4
du_rsigop'45'x86_178 ::
  MAlonzo.Code.Once.SigOp.Info.T_SigOpInfo_102 ->
  [MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8] ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_30]
du_rsigop'45'x86_178 v0 v1 v2
  = coe
      d_codeOr_162 (coe v1) (coe v2)
      (coe
         MAlonzo.Code.Once.Arith.Machine.Chain.du_chainSem_86
         (coe d_imm32'45'bound_10)
         (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v0)))
