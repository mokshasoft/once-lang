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

module MAlonzo.Code.Once.CCC.Target.X86Z45Z64.AbstractToX86 where

import MAlonzo.RTE (coe, erased, AgdaAny, addInt, subInt, mulInt,
                    quotInt, remInt, geqInt, ltInt, eqInt, add64, sub64, mul64, quot64,
                    rem64, lt64, eq64, word64FromNat, word64ToNat)
import qualified MAlonzo.RTE
import qualified Data.Text
import qualified MAlonzo.Code.Agda.Builtin.Equality
import qualified MAlonzo.Code.Agda.Builtin.List
import qualified MAlonzo.Code.Agda.Builtin.Sigma
import qualified MAlonzo.Code.Agda.Builtin.String
import qualified MAlonzo.Code.Data.List.Base
import qualified MAlonzo.Code.Data.Sum.Base
import qualified MAlonzo.Code.Once.CCC.Codegen.SigOpCall
import qualified MAlonzo.Code.Once.CCC.Label
import qualified MAlonzo.Code.Once.CCC.Machine.SMCore
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.CodeGen.Primitives
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop
import qualified MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax
import qualified MAlonzo.Code.Once.SigOp.Info
import qualified MAlonzo.Code.Once.Spec.Name
import qualified MAlonzo.Code.Once.Spec.Type
import qualified MAlonzo.Code.Once.Target.GpOrder
import qualified MAlonzo.Code.Once.Target.Symbol
import qualified MAlonzo.Code.Once.Target.SymbolFresh
import qualified MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg

-- Once.CCC.Target.X86-64.AbstractToX86.slot-to-disp
d_slot'45'to'45'disp_10 :: Integer -> Integer
d_slot'45'to'45'disp_10 v0
  = coe
      mulInt (coe v0)
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slot'45'size_142)
-- Once.CCC.Target.X86-64.AbstractToX86.heap-code
d_heap'45'code_14 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_heap'45'code_14 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
                (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40)
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                      (coe v0))))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'sym_20
                         (coe
                            MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                         (coe (0 :: Integer)))))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ja'45'sym_122
                      (coe
                         MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Target.X86-64.AbstractToX86.stack-code
d_stack'45'code_18 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_stack'45'code_18 v0
  = case coe v0 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'sym_20
                      (coe
                         MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                      (coe (0 :: Integer)))))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                         (coe v0))))
                (coe
                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                         (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                         (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
                   (coe
                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ja'45'sym_122
                         (coe
                            MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))
-- Once.CCC.Target.X86-64.AbstractToX86.lower-slow
d_lower'45'slow_22 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_lower'45'slow_22 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
         (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40)
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
               (coe addInt (coe v0) (coe v1)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
               (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
               (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ja'45'sym_122
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                     (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                     (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
               (coe
                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                  (coe
                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                        (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                           (coe v1))))
                  (coe
                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                     (coe
                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'sym_20
                              (coe
                                 MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                              (coe (0 :: Integer))))
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                           (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)))
                     (coe
                        MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                        (coe
                           MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_local'45'2_120)
                        (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
-- Once.CCC.Target.X86-64.AbstractToX86.lower-code
d_lower'45'code_28 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_lower'45'code_28 v0 v1
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'sym_20
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
               (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                  (coe v1))))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                  (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                  (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
            (coe
               MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
               (coe
                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jbe'45'fwd2_112)
               (coe d_lower'45'slow_22 (coe v0) (coe v1)))))
-- Once.CCC.Target.X86-64.AbstractToX86.push-room
d_push'45'room_34 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_push'45'room_34
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jae'45'sym_124
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Target.X86-64.AbstractToX86.top-room
d_top'45'room_36 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_top'45'room_36 v0
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
         (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40)
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
               (coe v0))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
               (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
               (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
         (coe
            MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ja'45'sym_122
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
            (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
-- Once.CCC.Target.X86-64.AbstractToX86.fits-code
d_fits'45'code_40 ::
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_fits'45'code_40
  = coe
      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
            (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40))
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
            (coe
               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'sym_20
               (coe
                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
               (coe (0 :: Integer)))))
      (coe
         MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
         (coe
            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ja'45'sym_122
            (coe
               MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
         (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
-- Once.CCC.Target.X86-64.AbstractToX86.room-code
d_room'45'code_42 ::
  Integer ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_room'45'code_42 v0 v1
  = case coe v1 of
      0 -> coe d_heap'45'code_14 (coe v0)
      _ -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_lower'45'code_28 (coe v0) (coe v1))
             (coe d_heap'45'code_14 (coe v0))
-- Once.CCC.Target.X86-64.AbstractToX86.reg-for
d_reg'45'for_50 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractReg_54 ->
  MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.T_Reg_8
d_reg'45'for_50 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Input1_56
        -> coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdi_20
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Output_58
        -> coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_Gp_60 v1
        -> coe
             MAlonzo.Code.Once.Target.GpOrder.du_at_90
             MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.d_gp'45'order_54 v1
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.AbstractToX86.ext-move
d_ext'45'move_54 ::
  Bool -> [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_ext'45'move_54 v0
  = if coe v0
      then coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsi_18))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      else coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
-- Once.CCC.Target.X86-64.AbstractToX86.SigOpLower.sigop-code
d_sigop'45'code_58 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_sigop'45'code_58 v0 v1 v2 v3 v4 v5
  = coe
      MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_sigop'45'code_26
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call'45'sym_92)
      (coe d_ext'45'move_54) v3 v4 v5
-- Once.CCC.Target.X86-64.AbstractToX86.SigOpLower.sigop-code-ext
d_sigop'45'code'45'ext_60 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_60 = erased
-- Once.CCC.Target.X86-64.AbstractToX86.SigOpLower.sigop-code-int
d_sigop'45'code'45'int_62 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_62 = erased
-- Once.CCC.Target.X86-64.AbstractToX86.sigop-code
d_sigop'45'code_70 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_sigop'45'code_70 ~v0 ~v1 ~v2 = du_sigop'45'code_70
du_sigop'45'code_70 ::
  MAlonzo.Code.Data.Sum.Base.T__'8846'__30 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
du_sigop'45'code_70
  = coe
      MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_sigop'45'code_26
      (coe
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call'45'sym_92)
      (coe d_ext'45'move_54)
-- Once.CCC.Target.X86-64.AbstractToX86.sigop-code-int
d_sigop'45'code'45'int_82 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_Internal_224 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'int_82 = erased
-- Once.CCC.Target.X86-64.AbstractToX86.sigop-code-ext
d_sigop'45'code'45'ext_94 ::
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.Spec.Type.T_Ty_8 ->
  MAlonzo.Code.Once.SigOp.Info.T_SigOpSem_74 ->
  MAlonzo.Code.Once.SigOp.Info.T_External_250 ->
  Bool ->
  MAlonzo.Code.Agda.Builtin.String.T_String_6 ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_sigop'45'code'45'ext_94 = erased
-- Once.CCC.Target.X86-64.AbstractToX86.head-reg-word
d_head'45'reg'45'word_96 :: Integer
d_head'45'reg'45'word_96 = coe (3 :: Integer)
-- Once.CCC.Target.X86-64.AbstractToX86.recOf
d_recOf_98 ::
  Bool ->
  Integer ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36
d_recOf_98 v0 v1
  = if coe v0
      then coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r14_38)
      else coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'sym_20
                (coe
                   MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                (coe d_slot'45'to'45'disp_10 (coe v1)))
-- Once.CCC.Target.X86-64.AbstractToX86.linkCode
d_linkCode_104 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_linkCode_104 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
              (coe
                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                 (coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                    (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                 (coe v0))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46 (coe v1)
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                       (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)) in
    coe
      (case coe v0 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46 (coe v1)
                   (coe v0))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v2)
-- Once.CCC.Target.X86-64.AbstractToX86.nextCode
d_nextCode_114 ::
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_nextCode_114 v0 v1
  = let v2
          = coe
              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
              (coe
                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                 (coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                    (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                 (coe v0))
              (coe
                 MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                 (coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46 (coe v1)
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                       (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)))
                 (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)) in
    coe
      (case coe v1 of
         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38 v3
           -> coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46 (coe v1)
                   (coe v0))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
         _ -> coe v2)
-- Once.CCC.Target.X86-64.AbstractToX86.place-of
d_place'45'of_124 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_Place_3732 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36
d_place'45'of_124 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'slot_3734 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)
                (coe d_slot'45'to'45'disp_10 (coe v1)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 v1 v2
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                (coe d_reg'45'for_50 (coe v1))
                (coe d_slot'45'to'45'disp_10 (coe v2)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 v1
        -> coe
             d_recOf_98 (coe eqInt (coe v1) (coe d_head'45'reg'45'word_96))
             (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.AbstractToX86.ropnd-of
d_ropnd'45'of_134 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_ROpnd_784 ->
  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Operand_36
d_ropnd'45'of_134 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'reg_786 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
             (coe d_reg'45'for_50 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'at_788 v1 v2
        -> coe
             d_place'45'of_124
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 (coe v1)
                (coe v2))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_ro'45'lit_790 v1
        -> coe
             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 (coe v1)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.AbstractToX86.spAdj
d_spAdj_144 ::
  (Integer ->
   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44) ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_spAdj_144 v0 v1
  = case coe v1 of
      0 -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      _ -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22 (coe v0 v1)
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
-- Once.CCC.Target.X86-64.AbstractToX86.compile-abstract
d_compile'45'abstract_152 ::
  MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760 ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_compile'45'abstract_152 v0
  = case coe v0 of
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'load_3762 v1 v2
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'reg_3742 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe d_reg'45'for_50 (coe v2)))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe d_reg'45'for_50 (coe v3))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'word_3744 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe d_reg'45'for_50 (coe v2)))
                       (coe d_place'45'of_124 (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'slot_3746 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
                       (coe d_reg'45'for_50 (coe v2))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                          (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)
                          (coe d_slot'45'to'45'disp_10 (coe v3))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'addr'45'at_3748 v3 v4
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
                       (coe d_reg'45'for_50 (coe v2))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                          (coe d_reg'45'for_50 (coe v3))
                          (coe d_slot'45'to'45'disp_10 (coe v4))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'tag_3750 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe d_reg'45'for_50 (coe v2)))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'const_3756 v3 v4 v5
               -> coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.CodeGen.Primitives.du_compile'45'const_30
                    (coe d_reg'45'for_50 (coe v2)) (coe v4) (coe v5)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_s'45'code_3758 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
                       (coe d_reg'45'for_50 (coe v2))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'label_18
                          (coe v3)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'store_3764 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                (coe d_place'45'of_124 (coe v2))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                   (coe d_reg'45'for_50 (coe v1))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'call'45'closure_3766
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call_90
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r12_34)
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slot'45'size_142))))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'sigop_3772 v1 v2 v3
        -> coe
             du_sigop'45'code_70
             (coe
                MAlonzo.Code.Once.SigOp.Info.du_sigop'45'owner_274
                (coe MAlonzo.Code.Once.SigOp.Info.d_sem_118 (coe v3)))
             (coe
                MAlonzo.Code.Once.CCC.Codegen.SigOpCall.du_block'45'answer_10
                (coe MAlonzo.Code.Once.SigOp.Info.d_conB_122 (coe v3)))
             (MAlonzo.Code.Once.Target.Symbol.d_once'45'symbol'45'path_74
                (coe MAlonzo.Code.Once.SigOp.Info.d_name_116 (coe v3)))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'save'45'closure'45'reg_3774
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r12_34))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdi_20)))
             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'alloc'45'heap_3776 v1 v2
        -> coe
             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
             (coe
                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                   (coe d_reg'45'for_50 (coe v1)))
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40)))
             (coe
                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                (coe
                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40))
                   (coe
                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                      (coe
                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                         (coe v2))))
                (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'reg'45'op_3778 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'nz_898
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                          (coe (1 :: Integer))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sbb_54
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                                (coe (1 :: Integer))))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_out'45'z_900
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_test_80
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_setcc_74
                          (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cc'45'e_24)
                          (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_movzb_76
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10)
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rax_10))
                          (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'dead_902 v2
               -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'bit_904 v2
               -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_r'45'sigop_910 v2 v3 v4 v5 v6
               -> coe
                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.du_rsigop'45'x86_128
                    (coe v4)
                    (coe
                       MAlonzo.Code.Data.List.Base.du_map_22 (coe d_ropnd'45'of_134)
                       (coe v5))
                    (coe d_reg'45'for_50 (coe v6))
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'ctrl_3780 v1
        -> case coe v1 of
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'label_3670 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_label_126
                       (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'jmp_3672 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jmp_82
                       (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'tag'45'zero_3674 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rdi_20)
                             (coe (0 :: Integer))))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                          (coe (0 :: Integer))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je_84
                          (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v2)))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'branch'45'reg_3676 v2 v3 v4
               -> case coe v2 of
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'tag_888 v5
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_test_80
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                        (coe d_reg'45'for_50 (coe v5)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                        (coe d_reg'45'for_50 (coe v5))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je_84
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_test_80
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                        (coe d_reg'45'for_50 (coe v5)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                        (coe d_reg'45'for_50 (coe v5))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jne_86
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'cmp_890 v5 v6 v7
                      -> coe
                           MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                           (coe
                              MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                 (coe d_reg'45'for_50 (coe v6)))
                              (coe d_ropnd'45'of_134 (coe v7)))
                           (coe
                              MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                              (coe
                                 MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jcc_88
                                 (coe
                                    MAlonzo.Code.Once.CCC.Target.X86Z45Z64.RegSigop.d_ccOf_96
                                    (coe v5) (coe v3))
                                 (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                              (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'zf_892 v5
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jne_86
                                     (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je_84
                                     (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                  (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
                    MAlonzo.Code.Once.CCC.Machine.SMCore.C_cd'45'mem_894 v5 v6
                      -> if coe v3
                           then coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
                                     (coe
                                        d_place'45'of_124
                                        (coe
                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736
                                           (coe v5) (coe v6)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                                        (coe (0 :: Integer))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je_84
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                           else coe
                                  MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                  (coe
                                     MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
                                     (coe
                                        d_place'45'of_124
                                        (coe
                                           MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736
                                           (coe v5) (coe v6)))
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                                        (coe (0 :: Integer))))
                                  (coe
                                     MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                     (coe
                                        MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_jne_86
                                        (coe MAlonzo.Code.Once.CCC.Label.C_once_30 (coe v4)))
                                     (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
                    _ -> MAlonzo.RTE.mazUnreachableError
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'entry_3678 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_label_126
                       (coe MAlonzo.Code.Once.CCC.Label.C_callee_34 (coe v2)))
                    (coe
                       d_spAdj_144
                       (coe
                          (\ v4 ->
                             coe
                               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52
                               (coe
                                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                  (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24))
                               (coe
                                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 (coe v4))))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                          (coe v3)))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'ret_3680 v2
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe
                       d_spAdj_144
                       (coe
                          (\ v3 ->
                             coe
                               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50
                               (coe
                                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                  (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24))
                               (coe
                                  MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42 (coe v3))))
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                          (coe v2)))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ret_96)
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'fn_3682 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call'45'l_94
                       (coe
                          MAlonzo.Code.Once.CCC.Label.C_callee_34
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'start_3684 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_lea_48
                       (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_base'43'disp_14
                          (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40)
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                             (coe addInt (coe v2) (coe v3)))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_cmp_78
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_ja'45'sym_122
                             (coe
                                MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'exhausted'45'symbol_170))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24))
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                                      (coe v2))))
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_rsp_24)))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_sub_52
                                      (coe
                                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                         (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                                      (coe
                                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                                         (coe
                                            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                                            (coe v3))))
                                   (coe
                                      MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                      (coe
                                         MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                                         (coe
                                            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mem_40
                                            (coe
                                               MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_rip'43'sym_20
                                               (coe
                                                  MAlonzo.Code.Once.Target.SymbolFresh.d_alloc'45'record'45'symbol_178)
                                               (coe (0 :: Integer))))
                                         (coe
                                            MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                            (coe
                                               MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)))
                                      (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'leave_3686
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call'45'sym_92
                       (coe
                          MAlonzo.Code.Once.Target.SymbolFresh.d_host'45'leave'45'symbol_164))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push_3688 v2
               -> coe
                    MAlonzo.Code.Data.List.Base.du__'43''43'__32
                    (coe d_push'45'room_34)
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_push_98
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                             (coe d_reg'45'for_50 (coe v2))))
                       (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'pop_3690 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_pop_100
                       (coe d_reg'45'for_50 (coe v2)))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'push'45'at_3692 v2 v3
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                       (coe
                          d_place'45'of_124
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 (coe v2)
                             (coe v3))))
                    (coe
                       MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_test_80
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32))
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                             (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_je'45'fwd3_116)
                          (coe
                             MAlonzo.Code.Data.List.Base.du__'43''43'__32
                             (coe d_push'45'room_34)
                             (coe
                                MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_push_98
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                      (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r11_32)))
                                (coe
                                   MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_local'45'3_118)
                                   (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16))))))
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'keep_3694 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_push_98
                       (coe
                          MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                          (coe d_reg'45'for_50 (coe v2))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             MAlonzo.Code.Once.CCC.Machine.SMCore.C_c'45'call'45'top_3696 v2
               -> coe
                    MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                    (coe
                       MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_call'45'l_94
                       (coe
                          MAlonzo.Code.Once.CCC.Label.C_callee_34
                          (coe MAlonzo.Code.Once.CCC.Label.C_e'45'fn_26 (coe v2))))
                    (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)
             _ -> MAlonzo.RTE.mazUnreachableError
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'heap_3782 v1
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'room_3784 v1
        -> coe
             d_room'45'code_42
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45'h_3726 (coe v1))
             (coe
                MAlonzo.Code.Once.CCC.Machine.SMCore.d_room'45's_3728 (coe v1))
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'free'45'chain_3786 v1 v2 v3
        -> coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16
      MAlonzo.Code.Once.CCC.Machine.SMCore.C_instr'45'list_3788 v1
        -> let v2 = coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16 in
           coe
             (case coe v1 of
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'bumpt_920 v3 v4
                  -> coe
                       MAlonzo.Code.Data.List.Base.du__'43''43'__32
                       (coe d_top'45'room_36 (coe v4))
                       (coe
                          MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                          (coe
                             MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_mov_46
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                (coe d_reg'45'for_50 (coe v3)))
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40)))
                          (coe
                             MAlonzo.Code.Agda.Builtin.List.C__'8759'__22
                             (coe
                                MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_add_50
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_reg_38
                                   (coe MAlonzo.Code.Once.Target.X86Z45Z64.PhysReg.C_r15_40))
                                (coe
                                   MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.C_imm_42
                                   (coe
                                      MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.d_slots_144
                                      (coe v4))))
                             (coe MAlonzo.Code.Agda.Builtin.List.C_'91''93'_16)))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'fits_922
                  -> coe d_fits'45'code_40
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'room_924 v3
                  -> coe d_top'45'room_36 (coe v3)
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'link_926 v3 v4
                  -> coe
                       d_linkCode_104
                       (coe
                          d_place'45'of_124
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v4)))
                       (coe
                          d_place'45'of_124
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 (coe v3)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3790)))
                MAlonzo.Code.Once.CCC.Machine.SMCore.C_l'45'next_928 v3 v4
                  -> coe
                       d_nextCode_114
                       (coe
                          d_place'45'of_124
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'at_3736 (coe v3)
                             (coe MAlonzo.Code.Once.CCC.Machine.SMCore.d_free'45'link_3790)))
                       (coe
                          d_place'45'of_124
                          (coe
                             MAlonzo.Code.Once.CCC.Machine.SMCore.C_p'45'rec_3738 (coe v4)))
                _ -> coe v2)
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.AbstractToX86.compile-trace-cnt
d_compile'45'trace'45'cnt_296 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
d_compile'45'trace'45'cnt_296 ~v0 v1 v2
  = du_compile'45'trace'45'cnt_296 v1 v2
du_compile'45'trace'45'cnt_296 ::
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Sigma.T_Σ_14
du_compile'45'trace'45'cnt_296 v0 v1
  = case coe v1 of
      []
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32 (coe v0) (coe v1)
      (:) v2 v3
        -> coe
             MAlonzo.Code.Agda.Builtin.Sigma.C__'44'__32
             (coe
                MAlonzo.Code.Agda.Builtin.Sigma.d_fst_28
                (coe du_compile'45'trace'45'cnt_296 (coe v0) (coe v3)))
             (coe
                MAlonzo.Code.Data.List.Base.du__'43''43'__32
                (coe d_compile'45'abstract_152 (coe v2))
                (coe
                   MAlonzo.Code.Agda.Builtin.Sigma.d_snd_30
                   (coe du_compile'45'trace'45'cnt_296 (coe v0) (coe v3))))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.AbstractToX86.compile-trace
d_compile'45'trace_314 ::
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  [MAlonzo.Code.Once.CCC.Target.X86Z45Z64.Syntax.T_Instr_44]
d_compile'45'trace_314 v0
  = case coe v0 of
      [] -> coe v0
      (:) v1 v2
        -> coe
             MAlonzo.Code.Data.List.Base.du__'43''43'__32
             (coe d_compile'45'abstract_152 (coe v1))
             (coe d_compile'45'trace_314 (coe v2))
      _ -> MAlonzo.RTE.mazUnreachableError
-- Once.CCC.Target.X86-64.AbstractToX86.compile-trace-cnt-agrees
d_compile'45'trace'45'cnt'45'agrees_326 ::
  MAlonzo.Code.Once.Spec.Name.T_CanonicalName_6 ->
  Integer ->
  [MAlonzo.Code.Once.CCC.Machine.SMCore.T_AbstractInstr_3760] ->
  MAlonzo.Code.Agda.Builtin.Equality.T__'8801'__12
d_compile'45'trace'45'cnt'45'agrees_326 = erased
